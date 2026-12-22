import Critical.TransitMomentRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

variable {Z I : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  [Fintype I] {M : ℕ} {A H V e : ℝ}

def constant₁ := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*(16*Real.exp 5))*Real.sqrt (64+1)
def constant₂ := 8*(16*Real.exp 5)*(64+1)

theorem bounded_sum (ha : 1 ≤ A) (hh : 0 < H) (hv : 0 ≤ V)
    (hi : (Fintype.card I : ℝ) ≤ V^2) (hm : (M : ℝ) ≤ Real.exp A)
    (c : I → Fin M) (F G : I → Z → ℝ)
    (hind : ∀ k, iIndepFun (fun i : {i // c i = k} => G i.1) μ)
    (hg : ∀ i, Measurable (G i)) (hh' : ∀ i z, |G i z| ≤ H)
    (hl : ∀ᵐ z ∂μ, ∀ i, |F i z - G i z| ≤ e)
    (he : ∀ i, (∫ z, G i z ∂μ) = ∫ z, F i z ∂μ)
    (X : Z → ℝ) (hx : ∀ z, X z = ∑ i, (F i z - ∫ u, F i u ∂μ)) :
    μ.real {z | (M:ℝ)*(H*A*(constant₁*V+constant₂)) + (Fintype.card I:ℝ)*e <
      |X z|} ≤ 4*Real.exp (-(64*A)) := by
  classical
  let J (k : Fin M) := {i // c i = k}
  have hw (k : Fin M) : (1:ℝ)^4*(∑ _i : J k, (1:ℝ)^2) ≤ V^2 := by
    have hu : (Fintype.card (J k):ℝ) ≤ Fintype.card I :=
      Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    simpa using hu.trans hi
  have hp (i : I) (p : ℕ) : Integrable (fun z => |G i z|^p) μ := by
    refine (integrable_const (H^p)).mono'
      (((hg i).abs.pow_const _).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_pow,abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh' _ _) _
  have ha₀ := zero_lt_one.trans_le ha
  have hmom (i : I) (p : ℕ) : (∫ z, |G i z|^p ∂μ) ≤
      (H*A*(1+Real.log A)^0/A+(H*A/A)*p)^p := by
    have hu : H ≤ H*A*(1+Real.log A)^0/A+(H*A/A)*p := by
      rw [pow_zero,mul_one,mul_div_cancel_right₀ _ ha₀.ne']
      exact le_add_of_nonneg_right (by positivity)
    refine (integral_mono (hp i p) (integrable_const (H^p))
      (fun z => pow_le_pow_left₀ (abs_nonneg _) (hh' _ z) p)).trans ?_
    simpa using pow_le_pow_left₀ hh.le hu p
  let w (k : Fin M) (_i : J k) := (1:ℝ)
  let Y (k : Fin M) (i : J k) := G i.1
  have hd : ∀ᵐ z ∂μ, |X z-∑ k, ∑ i : J k, (1:ℝ)^2*w k i*(Y k i z-∫ u, Y k i u ∂μ)| ≤
      (Fintype.card I : ℝ)*e := by
    filter_upwards [hl] with z hz
    let a : Sigma J ≃ I :=
      { toFun := fun u => u.2.1
        invFun := fun i => ⟨c i,⟨i,rfl⟩⟩
        left_inv := by rintro ⟨k,i,hk⟩; cases hk; rfl
        right_inv := fun _ => rfl }
    have hsum := Equiv.sum_comp a (fun i => G i z - ∫ u, G i u ∂μ)
    rw [Fintype.sum_sigma] at hsum
    simp only [one_pow,w,one_mul]
    rw [show (∑ k, ∑ i : J k, (Y k i z-∫ u, Y k i u ∂μ)) =
        ∑ i, (G i z - ∫ u, G i u ∂μ) from hsum,hx,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i (_hi : i ∈ Finset.univ) =>
      show |(F i z - ∫ u, F i u ∂μ) - (G i z - ∫ u, G i u ∂μ)| ≤ e by
        rw [he i,sub_sub_sub_cancel_right]
        exact hz i)
  have hc : (Fintype.card (Fin M):ℝ) ≤ Real.exp (A*(1:ℝ)^2) := by simpa using hm
  have hz := measure_nonlinearLocalApprox_single_increment_le X Y (fun _ _ => hg _)
    hind 0 (show 0 ≤ H*A by positivity) (show 0 < H*A by positivity) le_rfl
    (sq_nonneg V) zero_lt_one zero_lt_one ha zero_lt_one
    (by norm_num : (0:ℝ) < 64) hc (fun _ _ => hp _) (fun _ _ => hmom _) w
    (fun _ _ => (abs_one.le)) hw hd
  simp only [Fintype.card_fin,pow_zero,one_pow,mul_one,one_mul,Real.sqrt_mul (sq_nonneg V),
    Real.sqrt_sq hv] at hz
  have hu : 1/Real.sqrt A ≤ 1 := (div_le_one (Real.sqrt_pos.mpr ha₀)).mpr
    (Real.one_le_sqrt.mpr ha)
  refine (measureReal_mono ?_).trans hz
  intro z hZ
  simp only [Set.mem_setOf_eq] at hZ ⊢
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg M)) le_rfl) hZ
  unfold constant₁ constant₂
  exact le_trans (add_le_add (mul_le_of_le_one_right (by positivity) hu) le_rfl)
    (le_of_eq (by ring))

end Gauge.Strip
end Critical.Shield.Method.Vary
