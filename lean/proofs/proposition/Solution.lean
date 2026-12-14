-- trureturing-ref: ad68f17dff9d0958a157d8488d4235ccbf98eaae
import Target
import D5.S3.Geometry.Polygons.Roldan.FourPiece.LowerBound

private def cellEquiv :
    RoldanFourPieceBound.Cell ≃ D5.S3.Geometry.Polygons.Roldan.Lattice.Cell where
  toFun c := ⟨c.x, c.y, c.upper⟩
  invFun c := ⟨c.x, c.y, c.upper⟩
  left_inv := by
    rintro ⟨x, y, upper⟩
    rfl
  right_inv := by
    rintro ⟨x, y, upper⟩
    rfl

private def mappedPieces (p : RoldanFourPieceBound.Pieces) :
    D5.S3.Geometry.Polygons.Roldan.FourPiece.Pieces4 :=
  fun i => (p i).map cellEquiv.toEmbedding

private theorem mem_mappedPieces (p : RoldanFourPieceBound.Pieces) (i : Fin 4) (c : RoldanFourPieceBound.Cell) :
    cellEquiv c ∈ mappedPieces p i ↔ c ∈ p i := by
  change cellEquiv.toEmbedding c ∈ (p i).map cellEquiv.toEmbedding ↔ c ∈ p i
  constructor
  · intro hc
    obtain ⟨d, hd, hdc⟩ := Finset.mem_map.mp hc
    exact cellEquiv.injective hdc ▸ hd
  · intro hc
    exact Finset.mem_map.mpr ⟨c, hc, rfl⟩

private theorem mapped_piece (p : RoldanFourPieceBound.Pieces) (i : Fin 4) :
    D5.S3.Geometry.Polygons.Roldan.FourPiece.piece (mappedPieces p) i = RoldanFourPieceBound.piece p i := by
  ext z
  change z ∈ D5.S3.Geometry.Polygons.Roldan.Lattice.realization ((p i).map cellEquiv.toEmbedding) ↔
    z ∈ RoldanFourPieceBound.piece p i
  simp only [D5.S3.Geometry.Polygons.Roldan.Lattice.realization, Set.mem_iUnion,
    RoldanFourPieceBound.piece, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, hc, hz⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
    exact ⟨d, hd, hz⟩
  · rintro ⟨c, hc, hz⟩
    exact ⟨cellEquiv c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, hz⟩

private theorem mapped_partitions {n : ℤ} {p : RoldanFourPieceBound.Pieces}
    (hp : RoldanFourPieceBound.Partitions n p) :
    D5.S3.Geometry.Polygons.Roldan.FourPiece.Partitions n (mappedPieces p) := by
  constructor
  · ext c
    obtain ⟨d, rfl⟩ := cellEquiv.surjective c
    rw [(D5.S3.Geometry.Polygons.Roldan.Lattice.hex n).mem_cells]
    constructor
    · intro hc
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      exact (hp.cover d).mp ⟨i, (mem_mappedPieces p i d).mp hi⟩
    · intro hc
      obtain ⟨i, hi⟩ := (hp.cover d).mpr hc
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (mem_mappedPieces p i d).mpr hi⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro c hi hj
    obtain ⟨d, rfl⟩ := cellEquiv.surjective c
    exact (Finset.disjoint_left.mp (hp.disjoint hij))
      ((mem_mappedPieces p i d).mp hi) ((mem_mappedPieces p j d).mp hj)
  · intro i
    obtain ⟨c, hc⟩ := hp.nonempty i
    exact ⟨cellEquiv c, (mem_mappedPieces p i c).mpr hc⟩
  · intro i
    rw [mapped_piece p i]
    exact hp.convex i

private theorem mapped_noncongruent {p : RoldanFourPieceBound.Pieces}
    (hnc : RoldanFourPieceBound.Noncongruent p) :
    D5.S3.Geometry.Polygons.Roldan.FourPiece.Noncongruent (mappedPieces p) := by
  intro i j hij
  rw [mapped_piece p i, mapped_piece p j]
  exact hnc hij

private theorem mapped_areas (p : RoldanFourPieceBound.Pieces) :
    D5.S3.Geometry.Polygons.Roldan.FourPiece.areas (mappedPieces p) = RoldanFourPieceBound.areas p := by
  have h : D5.S3.Geometry.Polygons.Roldan.FourPiece.area (mappedPieces p) =
      RoldanFourPieceBound.area p := by
    funext i
    change (((p i).map cellEquiv.toEmbedding).card : ℤ) = ((p i).card : ℤ)
    rw [Finset.card_map]
  unfold D5.S3.Geometry.Polygons.Roldan.FourPiece.areas RoldanFourPieceBound.areas
  rw [h]

private theorem spread_eq (s t : Finset ℤ) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s = t) : s.max' hs - s.min' hs = t.max' ht - t.min' ht := by
  subst t
  rfl

private theorem mapped_defect (p : RoldanFourPieceBound.Pieces) :
    D5.S3.Geometry.Polygons.Roldan.FourPiece.defect (mappedPieces p) = RoldanFourPieceBound.defect p :=
  spread_eq _ _ (D5.S3.Geometry.Polygons.Roldan.FourPiece.areas_nonempty (mappedPieces p))
    (RoldanFourPieceBound.areasNonempty p) (mapped_areas p)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn p hp hnc
  have h := D5.S3.Geometry.Polygons.Roldan.FourPiece.four_piece_defect_lower_bound hn
    (mapped_partitions hp) (mapped_noncongruent hnc)
  rw [mapped_defect p] at h
  change min n ((2 * RoldanFourPieceBound.delta4 n hn + 2) / 3) ≤ RoldanFourPieceBound.defect p at h
  exact h
