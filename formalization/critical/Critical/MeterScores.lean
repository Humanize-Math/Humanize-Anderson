import Critical.RadialComparison
import Critical.JointMask
import Critical.MaskOptimizer

/-! The two switches are saturated, so a relative bound for the
Dirichlet forms gives a uniform additive bound on the decisions
even for an unbounded family of probes. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000

variable {a b : RealAxis.HeatSymbol} {A B : Hamiltonian} {t δ ε : ℝ}

theorem Above.relative (h : Above a A b B t ε) (ht : 0 < t) (hd : 0 < δ)
    (he : 0 ≤ ε) (ha : Screen.Lower a (Screen.form A) t δ)
    (S : Set UnitTorus) (p : UnitTorusL2) :
    Local.reading b B t S p ≤ (1+ε)*Local.reading a A t S p := by
  rw [Local.reading,Local.reading,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht.le
  apply csSup_le ⟨0,Local.zero _ _ _ _ _⟩
  rintro _ ⟨u,hu,rfl⟩
  have hc : 0 < 1+ε := by positivity
  have hl := Local.test S p ht hd ha (Local.supported_smul hu (((1+ε)⁻¹:ℝ):ℂ))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hc.le)
  rw [Local.trial_scale]
  unfold Local.trial
  let w := 1+ε
  have hw : w*w⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hf : w*(w⁻¹)^2 = w⁻¹ := by rw [sq,← mul_assoc,hw,one_mul]
  change _ ≤ w*((w⁻¹)^2*_ + 2*w⁻¹*(1-w⁻¹)*_)
  rw [mul_add,← mul_assoc,hf,← mul_assoc w _ (⟪p,(u:UnitTorusL2)⟫_ℂ).re,
    ← mul_assoc w  _ (1-w⁻¹),mul_left_comm w 2 w⁻¹,hw]
  have hu' := mul_le_mul_of_nonneg_left (h u) (inv_nonneg.mpr hc.le)
  rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at hu'
  unfold w
  linarith only [hu']

private theorem clip_score {m : ℕ} [NeZero m] (x y : Fin m → ℝ)
    {K : ℝ} (hk : 0 < K) (he : 0 ≤ ε) (h : ∀ i, x i ≤ (1+ε)*y i) :
    min (score x) K - min (score y) K ≤ ε*(K+1) := by
  rcases le_total (score y) K with hy|hy
  · rw [min_eq_left hy,sub_le_iff_le_add,add_comm]
    refine (min_le_left _ _).trans (score_shift x y ?_)
    intro i
    have hu : y i ≤ K+1 := by linarith only [score_lower y i,hy]
    linarith only [h i,mul_le_mul_of_nonneg_left hu he]
  · rw [min_eq_right hy]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans (by positivity)

private theorem clip_ray {x y K : ℝ} (hk : 0 < K) (he : 0 ≤ ε)
    (h : x ≤ (1+ε)*y) : min x K - min y K ≤ ε*K := by
  rcases le_total y K with hy|hy
  · rw [min_eq_left hy]
    linarith only [min_le_left x K,h,mul_le_mul_of_nonneg_left hy he]
  · rw [min_eq_right hy]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans (by positivity)

private theorem clipped {H : ℝ} (hh : 0 < H) (hd : 0 < δ) (x y : ℝ) :
    decision H δ x y = decision H δ (min x (2*H)) (min y (6*δ)) := by
  have hc : first H (min x (2*H)) = first H x := by
    rcases le_total x (2*H) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,first_on hh le_rfl,first_on hh h]
  have hr : second δ (min y (6*δ)) = second δ y := by
    rcases le_total y (6*δ) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,second_off hd le_rfl,second_off hd h]
  rw [decision,decision,hc,hr]

theorem decision_change {Z : Type} [MeasurableSpace Z] {d e : Sample Z} {z : Z}
    (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ ε)
    (ha : Screen.Lower a (Screen.form (d.A z)) t δ)
    (hb : Screen.Lower b (Screen.form (e.A z)) t δ)
    (h : Above a (d.A z) b (e.A z) t ε) (g : Above b (e.A z) a (d.A z) t ε)
    (v : Probes) {H L : ℝ} (hh : 0 < H) (hl : 0 ≤ L) (hs : Switch L)
    (r R : ℝ) (x : UnitTorus) :
    |(v.choice d a ht r R H δ).F z x - (v.choice e b ht r R H δ).F z x| ≤
      (L/H+L/δ)*(ε*(2*H+1+6*δ)) := by
  simp only [Probes.choice,Probes.run]
  rw [clipped hh hd,clipped hh hd (score (fun i =>
    Local.reading b (e.A z) t (testing R x) (v.p i x)))]
  apply hs.decision_bound hl hh hd
  · refine le_trans (b := ε*(2*H+1)) ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) he)
    exact abs_sub_le_iff.mpr ⟨clip_score _ _ (by positivity) he
      (fun i => g.relative ht hd he hb _ _),clip_score _ _ (by positivity) he
      (fun i => h.relative ht hd he ha _ _)⟩
  · refine le_trans (b := ε*(6*δ)) ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) he)
    exact abs_sub_le_iff.mpr ⟨clip_ray (by positivity) he (h.rayleigh ht he ha _ _),
      clip_ray (by positivity) he (g.rayleigh ht he hb _ _)⟩

end Critical.Shield.VaryMatrix
