import Mathlib

abbrev RoldanFourPieceBound.Plane := ℝ × ℝ

-- Axial coordinates use two unit vectors meeting at 60 degrees.
structure RoldanFourPieceBound.Cell where
  x : ℤ
  y : ℤ
  upper : Bool
  deriving DecidableEq

private def RoldanFourPieceBound.diagonalLevel (c : RoldanFourPieceBound.Cell) : ℤ :=
  c.x + c.y + (if c.upper then 1 else 0)

def RoldanFourPieceBound.cellRegion (c : RoldanFourPieceBound.Cell) : Set RoldanFourPieceBound.Plane :=
  {z | ((c.x : ℝ) ≤ z.1 ∧ z.1 ≤ ((c.x + 1 : ℤ) : ℝ)) ∧
       ((c.y : ℝ) ≤ z.2 ∧ z.2 ≤ ((c.y + 1 : ℤ) : ℝ)) ∧
       ((RoldanFourPieceBound.diagonalLevel c : ℝ) ≤ z.1 + z.2 ∧
         z.1 + z.2 ≤ ((RoldanFourPieceBound.diagonalLevel c + 1 : ℤ) : ℝ))}

def RoldanFourPieceBound.cellInHexagon (n : ℤ) (c : RoldanFourPieceBound.Cell) : Prop :=
  -n ≤ c.x ∧ c.x + 1 ≤ n ∧ -n ≤ c.y ∧ c.y + 1 ≤ n ∧
    -n ≤ RoldanFourPieceBound.diagonalLevel c ∧ RoldanFourPieceBound.diagonalLevel c + 1 ≤ n

abbrev RoldanFourPieceBound.Pieces := Fin 4 → Finset RoldanFourPieceBound.Cell

def RoldanFourPieceBound.piece (p : RoldanFourPieceBound.Pieces) (i : Fin 4) : Set RoldanFourPieceBound.Plane :=
  {z | ∃ c ∈ p i, z ∈ RoldanFourPieceBound.cellRegion c}

structure RoldanFourPieceBound.Partitions (n : ℤ) (p : RoldanFourPieceBound.Pieces) : Prop where
  cover : ∀ c, (∃ i, c ∈ p i) ↔ RoldanFourPieceBound.cellInHexagon n c
  disjoint : Pairwise (fun i j => Disjoint (p i) (p j))
  nonempty : ∀ i, (p i).Nonempty
  convex : ∀ i, Convex ℝ (RoldanFourPieceBound.piece p i)

private def RoldanFourPieceBound.squaredNorm (z : RoldanFourPieceBound.Plane) : ℝ :=
  z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2

def RoldanFourPieceBound.Congruent (s t : Set RoldanFourPieceBound.Plane) : Prop :=
  ∃ f : RoldanFourPieceBound.Plane ≃ RoldanFourPieceBound.Plane, f '' s = t ∧
    ∀ z w, RoldanFourPieceBound.squaredNorm (f z - f w) = RoldanFourPieceBound.squaredNorm (z - w)

def RoldanFourPieceBound.Noncongruent (p : RoldanFourPieceBound.Pieces) : Prop :=
  Pairwise (fun i j =>
    ¬ RoldanFourPieceBound.Congruent (RoldanFourPieceBound.piece p i)
      (RoldanFourPieceBound.piece p j))

def RoldanFourPieceBound.area (p : RoldanFourPieceBound.Pieces) (i : Fin 4) : ℤ := (p i).card

noncomputable def RoldanFourPieceBound.areas (p : RoldanFourPieceBound.Pieces) : Finset ℤ :=
  Finset.univ.image (RoldanFourPieceBound.area p)

theorem RoldanFourPieceBound.areasNonempty (p : RoldanFourPieceBound.Pieces) : (RoldanFourPieceBound.areas p).Nonempty :=
  Finset.univ_nonempty.image _

noncomputable def RoldanFourPieceBound.defect (p : RoldanFourPieceBound.Pieces) : ℤ :=
  (RoldanFourPieceBound.areas p).max' (RoldanFourPieceBound.areasNonempty p) -
    (RoldanFourPieceBound.areas p).min' (RoldanFourPieceBound.areasNonempty p)

private def RoldanFourPieceBound.discrepancyCandidates (n : ℤ) : Finset ℤ :=
  (Finset.Ioo n (2 * n)).image (fun x => |2 * x ^ 2 - 5 * n ^ 2|)

private theorem RoldanFourPieceBound.discrepancyCandidatesNonempty
    (n : ℤ) (hn : 2 ≤ n) :
    (RoldanFourPieceBound.discrepancyCandidates n).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨n + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, rfl⟩⟩

noncomputable def RoldanFourPieceBound.delta4 (n : ℤ) (hn : 2 ≤ n) : ℤ :=
  (RoldanFourPieceBound.discrepancyCandidates n).min'
    (RoldanFourPieceBound.discrepancyCandidatesNonempty n hn)

/-- The chord-discrepancy lower bound answering the third subquestion of Section 10 (2). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℤ) (hn : 2 ≤ n) (p : RoldanFourPieceBound.Pieces),
    RoldanFourPieceBound.Partitions n p →
    RoldanFourPieceBound.Noncongruent p →
    min n ((2 * RoldanFourPieceBound.delta4 n hn + 2) / 3) ≤
      RoldanFourPieceBound.defect p
