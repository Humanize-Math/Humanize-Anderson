import Critical.SpatialRestartModerateRead
import Critical.SpatialRestartModerateBar
import Critical.TangentQuarticMaskBounds
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleCloseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleCloseProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Deep


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

namespace Moderate
variable {c Q : ℝ}

theorem close_region (hk : 0 < κ) (hkb : κ ≤ b) (hC : 0 < C) (hc : 0 < c) (hb : 0 < b) (_hγ : 0 < γ)
    (hγ' : γ ≤ c/2) (hd : 0 < d) (hQ : 0 < Q) (hM : 3 ≤ M) (hu : Q ≤ M)
    (h₁ : C*Real.exp (-(b*M)) ≤ d) (h₂ : C*Real.exp (-(c/2*Q)) ≤ d)
    (h₅ : ε*Real.exp κ ≤ d) (hs : 0 < s) {Y : Edge → ℂ}
    (hY : ∀ p q, s^4*‖Y (p,q)‖ ≤ C*Real.exp (-(c*(dist p q/s))))
    (x u : UnitTorus) (hu' : dist u x ≤ s) (p q : UnitTorus)
    (he : d/s^4*Real.exp (b*(dist u p/s)-γ*(dist p q/s)) < ‖Y (p,q)‖) :
    Peak (amplify x s κ γ Y) x s (M^2) ε := by
  rw [div_mul_eq_mul_div,div_lt_iff₀' (by positivity)] at he
  have ha := he.trans_le (hY p q)
  rw [← lt_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub] at ha
  have h₀ := mul_nonneg hb.le (div_nonneg (dist_nonneg : 0 ≤ dist u p) hs.le)
  have h₃ := mul_le_mul_of_nonneg_right hγ'
    (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  have h₄ := mul_nonneg hc.le (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  have hp : dist u p/s < M := by
    by_contra! h
    exact (not_lt_of_ge h₁) (ha.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h hb.le])) hC.le))
  have hq : dist p q/s < Q := by
    by_contra! h
    exact (not_lt_of_ge h₂) (ha.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₀,h₃,mul_le_mul_of_nonneg_left h hc.le])) hC.le))
  have hp' : dist p x < M*s+s := by
    rw [dist_comm u p] at hp
    exact (dist_triangle p u x).trans_lt (add_lt_add_of_lt_of_le ((div_lt_iff₀ hs).mp hp) hu')
  have hh : M*s + M*s + s ≤ M^2*s := by
    have hx : M+M+1 ≤ M^2 := by nlinarith only [hM]
    linarith only [mul_le_mul_of_nonneg_right hx hs.le]
  refine ⟨(p,q),?_,?_,?_⟩
  · change dist p x < _
    linarith only [hp',hh,hu,mul_pos hQ hs,mul_le_mul_of_nonneg_right hu hs.le]
  · change dist q x < _
    have ht := dist_triangle q p x
    rw [dist_comm q p] at ht
    linarith only [hp',ht,(div_lt_iff₀ hs).mp hq,hh,mul_le_mul_of_nonneg_right hu hs.le]
  · rw [norm_amplify,mul_left_comm]
    change ε < Real.exp (-weight s κ γ x p q)*(s^4*‖Y (p,q)‖)
    rw [Real.exp_neg,← div_eq_inv_mul,lt_div_iff₀ (Real.exp_pos _)]
    refine lt_of_le_of_lt ?_ he
    have hxp : dist x p/s ≤ 1 + dist u p/s := by
      have hh := dist_triangle x u p
      rw [dist_comm x u] at hh
      rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hs,one_mul]
      linarith only [hh,hu']
    have hw : weight s κ γ x p q ≤ κ + (b*(dist u p/s)-γ*(dist p q/s)) := by
      unfold weight
      linarith only [mul_le_mul_of_nonneg_left hxp hk.le,
        mul_le_mul_of_nonneg_right hkb (div_nonneg (dist_nonneg : 0 ≤ dist u p) hs.le)]
    by_cases hε : 0 ≤ ε
    · refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hε).trans ?_
      rw [Real.exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) (Real.exp_pos _).le).trans (by positivity)

theorem no_peak {Y : Edge → ℂ} (s κ γ : ℝ) (x : UnitTorus) (D d : ℝ)
    (hy : ∀ p q, s^4*‖Y (p,q)‖ ≤ d*Real.exp (weight s κ γ x p q)) :
    ¬ Peak (amplify x s κ γ Y) x s D d := by
  rintro ⟨⟨p,q⟩,_,_,hp⟩
  rw [norm_amplify,mul_left_comm,Real.exp_neg,← div_eq_inv_mul,lt_div_iff₀ (Real.exp_pos _)] at hp
  exact not_lt_of_ge (hy p q) hp

theorem stretch (hC : 0 < C) (_hξ : 0 < ξ) (_hK : 0 < K) (_hN : 1 < N) (κ : ℝ) :
    bar ((4*C*Real.exp κ)^2*K) ξ N = 4*C*bar K ξ N*Real.exp κ := by
  unfold bar
  rw [show (4*C*Real.exp κ)^2*K*ξ*Real.log N/N =
    (4*C*Real.exp κ)^2*(K*ξ*Real.log N/N) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  ring

theorem margin (hK : 0 < K) (hξ : 0 < ξ) (hC : 0 < C) :
    ∀ᶠ M in atTop, 1/M ≤ C*bar K ξ M := by
  filter_upwards [bar_scale hK hξ,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (1/C)] with M h hm h'
  have hp := zero_lt_one.trans hm
  have hh : 1 ≤ C*M^((1:ℝ)/2) := (div_le_iff₀' hC).mp h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 hC.le)
  rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hp.le,
    ← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity),one_mul]
  have h₀ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ M^((1:ℝ)/2))
  rwa [one_mul,mul_assoc,← Real.rpow_add hp,show (1:ℝ)/2+1/2 = 1 by norm_num,
    Real.rpow_one] at h₀

theorem shielded (hK : 0 < K) (hξ : 0 < ξ) (hC : 0 < C) (hc : 0 < c)
    (hγ : γ ≤ c/2) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ M in atTop, Real.exp (2*γ*M^2)*(B*Real.exp (-(c*M^3))) ≤
      (4*C*bar K ξ M)/4 := by
  filter_upwards [margin hK hξ hC,poly_inv hc B 1,eventually_ge_atTop (2:ℝ)] with M h hm hM
  rw [pow_one] at hm
  rw [mul_left_comm,←Real.exp_add,show 4*C*bar K ξ M/4 = C*bar K ξ M by ring]
  refine le_trans ?_ (hm.trans h)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
  have hu : M^2+M ≤ M^3 := by nlinarith only [hM,sq_nonneg (M-1),
    mul_le_mul_of_nonneg_right hM (sq_nonneg M)]
  linarith only [mul_le_mul_of_nonneg_right hγ (sq_nonneg M),mul_le_mul_of_nonneg_left hu hc.le]

theorem quiet_bar (hM : 1 ≤ M) (hu : 1/M ≤ d) (hκ : 0 < κ)
    (hr : Real.exp (-(κ/3)*M) ≤ 1/M)
    (hs : a.τ ≤ quarterTime t i) (h : ¬ flagged a W₀ j t M z x i) :
    Quiet a W₀ (ticks a) j (stepRadius t i) κ d z x := by
  have hm : 0 < M := by linarith
  intro l hl ha hb y hy
  have hh : stepRadius t i ^2 /d ≤ M*stepRadius t i^2 := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hu).trans_eq ?_
    rw [one_div,div_inv_eq_mul,mul_comm]
  have hd : M ≤ dist x y / stepRadius t i := by
    rw [le_div_iff₀ (step_pos t i)]
    exact le_of_not_gt fun hu' => h ⟨hs,l,hl,ha,hb.trans hh,y,hu'.le,hy⟩
  exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd
    (by linarith : -(κ/3) ≤ 0))) (hr.trans hu)


theorem quiet (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (o : Optic (Space Ω) β)
    (hK : 0 < K) (hξ : 0 < ξ) (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      a.i.length = M → AdmissibleRecord W₀ φ q m L B J a → j ≤ a.r.k →
      priorSafe a P j → a.τ ≤ quarterTime t i → ∀ x : UnitTorus,
      ∃ E, Reads W₀ φ a x (M^8*stepRadius t i) E ∧ (supply P).real E ≤ 1/M^11 ∧
        ∀ z ∉ E, ∀ y, dist y x ≤ stepRadius t i →
          Quiet a W₀ (ticks a) j (stepRadius t i) o.κ (bar K ξ M) z y := by
  obtain ⟨D,hd,hs⟩ := sites W₀ φ m prof hl hb
  filter_upwards [margin hK hξ zero_lt_one,hs,mask_budget_large (Ω:=Ω) q D,eventually_ge_atTop (1:ℝ),
    poly_inv (div_pos o.hk (by norm_num : (0:ℝ)<3)) 1 1] with M hu h₀ h₁ hM h₂
  rw [one_mul,pow_one] at h₂
  rw [one_mul] at hu
  intro a t i j hma ha hj hp hi x
  have hv := (scales ha).1.trans hma
  obtain ⟨E,he,hp',h⟩ := mask_cell ha hj hp (zero_lt_one.trans_le hM) hd
    (h₀ hv ha.origin) t i x
  rw [hma] at hp'
  exact ⟨E,he.mono (mul_le_mul_of_nonneg_right h₁.1 (step_pos _ _).le),
    hp'.trans (h₁.2 hv),fun z hz y hy => quiet_bar hM hu o.hk h₂ hi (h _ hz _ hy)⟩


end Moderate
end Critical.Shield.Spatial.Quartic
