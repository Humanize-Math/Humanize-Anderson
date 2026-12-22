import Critical.JointResidualCells

/-! Conditional expectation on the physical tape at a radius
depending on both the spatial scale and the deviation height. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000
open Critical.Shield.Method.PointCut

variable {Z I : Type} [MeasurableSpace Z] {μ : Measure Z} [Fintype I]
  {q L C z₀ : ℝ} {M k : ℕ}

theorem stack (hq : 0 < q) (hc : 1 ≤ C) (c : I → Fin M)
    (hcount : (M : ℝ) ≤ C*logMass q z₀^4) (w : I → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (ha : q^4*(∑ i, |w i|) ≤ C)
    (F G : I → Z → ℝ)
    (hi : ∀ a, iIndepFun (fun i : {i // c i = a} => G i.1) μ)
    (hg : ∀ i, Measurable (G i)) (he : ∀ i, (∫ z, G i z ∂μ) = ∫ z, F i z ∂μ)
    (hl : ∀ᵐ z ∂μ, ∀ i, |F i z - G i z| ≤ 2*(z₀^2*q^5/2))
    (hm : ∀ i (p : ℕ), Integrable (fun z => |G i z|^p) μ ∧
       (∫ z, |G i z|^p ∂μ) ≤ (C*(1+Real.log L)^k/L+(C/L)*p)^p)
    (X : Z → ℝ) (hx : ∀ z, X z = ∑ i, q^2*w i*(F i z - ∫ v, F i v ∂μ)) :
    Nonempty (PointCut.CellsAt μ L q z₀ C k 0 X) := by
  classical
  let J (a : Fin M) := {i // c i = a}
  let size (a : Fin M) := Fintype.card (J a)
  let f (a : Fin M) : Fin (size a) ≃ J a := (Fintype.equivFin _).symm
  let v (a : Fin M) (u : Fin (size a)) : I := (f a u).1
  have hv (a : Fin M) : Function.Injective (v a) :=
    Subtype.val_injective.comp (f a).injective
  refine ⟨⟨M,hcount,size,fun a u => G (v a u),fun a u => hg _,
    fun a => (hi a).precomp (f a).injective,fun a u p => (hm _ p).1,
    fun a u p => (hm _ p).2,fun a u => w (v a u),fun _ _ => (hw _).trans hc,?_,?_⟩⟩
  · intro a
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.le 4)) ha
    calc
      _ ≤ ∑ u, |w (v a u)| := Finset.sum_le_sum fun u _ => by
        rw [← sq_abs,sq]
        exact mul_le_of_le_one_right (abs_nonneg _) (hw _)
      _ = ∑ i ∈ Finset.univ.image (v a), |w i| := by rw [Finset.sum_image (hv a).injOn]
      _ ≤ ∑ i, |w i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => abs_nonneg _
  · let e : (Sigma J) ≃ I :=
      { toFun := fun u => u.2.1
        invFun := fun i => ⟨c i,⟨i,rfl⟩⟩
        left_inv := by rintro ⟨a,i,hi⟩; cases hi; rfl
        right_inv := fun _ => rfl }
    filter_upwards [hl] with z hz
    let H (i : I) := q^2*w i*(G i z - ∫ u, G i u ∂μ)
    have hsum : (∑ a, ∑ u, H (v a u)) = ∑ i, H i := by
      have hh := Equiv.sum_comp e H
      rw [Fintype.sum_sigma] at hh
      refine Eq.trans ?_ hh
      exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp (f a) (fun u => H u.1)
    rw [pow_zero,div_one]
    change |X z - ∑ a, ∑ u, H (v a u)| ≤ C*z₀^2*q^3
    rw [hsum,hx,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, (q^4*|w i|)*(z₀^2*q^3) := by
        apply Finset.sum_le_sum
        intro i _
        unfold H
        rw [he i,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos hq)]
        exact (mul_le_mul_of_nonneg_left (hz i) (by positivity : 0 ≤ q^2*|w i|)).trans_eq (by ring)
      _ ≤ C*z₀^2*q^3 := by
        rw [← Finset.sum_mul,← Finset.mul_sum,mul_assoc C]
        exact mul_le_mul_of_nonneg_right ha (by positivity)

variable {β N τ R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s) (i : Cutoff)
  (r : Seed.Mesh s N τ) {j n b : ℕ}

theorem active_grid (hj : j < r.k) (hn : 0 < n) (hr : 0 < R)
    (hb : 2*(2*R + m.padding φ i r j) ≤ (b:ℝ)/(n:ℝ))
    (hq : 0 < q) (hc : 1 ≤ C) (hcount : (((2*b+1)^4:ℕ):ℝ) ≤ C*logMass q z₀^4)
    (w : Cubes n → ℝ) (hw : ∀ u, |w u| ≤ 1) (ha : q^4*(∑ u, |w u|) ≤ C)
    (F : Cubes n → Tape j → ℝ) (hf : ∀ u, Measurable (F u))
    (hp : ∀ u (p : ℕ), Integrable
      (fun z => |F u (m.data W φ i r j z)|^p) (supply P))
    (hm : ∀ u (p : ℕ), (∫ z, |F u (m.data W φ i r j z)|^p ∂(supply P)) ≤
      (C*(1+Real.log L)^k/L+(C/L)*p)^p)
    (hd : ∀ u, ∀ x y : Tape j, (∀ a, ∀ z ∈ testing R (unitCoarseGridCentre n u),
       (x a z).re = (y a z).re) → |F u x - F u y| ≤ z₀^2*q^5/2)
    (X : Space Ω → ℝ)
    (hx : ∀ z, X z = ∑ u, q^2*w u*(F u (m.data W φ i r j z) -
      ∫ v, F u (m.data W φ i r j v) ∂(supply P))) :
    Nonempty (PointCut.CellsAt (supply P) L q z₀ C k 0 X) := by
  obtain ⟨c,G,hi,hg,he,hl,hm'⟩ := local_cells W φ m i r hj hn hr hb F hf hp hd
  exact stack hq hc c hcount w hw ha (fun u z => F u (m.data W φ i r j z)) G hi hg he hl
    (fun u p => ⟨(hm' u p).1,(hm' u p).2.trans (hm u p)⟩) X hx

end Critical.Shield.Alarm.OffBall.Source
