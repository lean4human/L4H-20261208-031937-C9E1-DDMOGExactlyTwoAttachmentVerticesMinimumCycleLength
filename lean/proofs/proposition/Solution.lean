-- trureturing-ref: 16ce4fe3b8422b0542e46736327f4bcae9168545
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments

open D5.S3.Combinatorics.EdgeLabeling
open DDMOGThreeNodeOrnaments
open AceskaLortRippergerSparsest14

private theorem twoNodeOrnamentLengths_eq (p : ℕ) :
    twoNodeOrnamentLengths p = DDMOGTwoNodeOrnaments.twoNodeLengths p := by
  ext L
  constructor
  · rintro ⟨hL, n, offset, balance⟩
    have : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm n
    have hBalance : WeightedSum.CycleLabelAt 2 (Fintype.card (Fin n)) offset := by
      rw [Fintype.card_fin]
      exact balance
    obtain ⟨h, ha⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mp ⟨offset, hBalance⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, hg, ha⟩
  · rintro ⟨hL, V, _, G, g, h, hG, hg, ha⟩
    have : NeZero L := ⟨by omega⟩
    obtain ⟨offset, balance⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, ha⟩
    exact ⟨hL, Fintype.card V, offset, balance⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp
  rw [twoNodeOrnamentLengths_eq p]
  exact DDMOGTwoNodeOrnaments.twoNode_minimum_lengths hp
