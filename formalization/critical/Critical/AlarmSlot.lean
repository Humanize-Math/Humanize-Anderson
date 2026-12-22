import Critical.AlarmPolar
import Critical.AlarmShell

/-! The two real readings that approximate a single normalized heat
slot. The data in the ball can be taken from an earlier layer, whose
testing region is smaller. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ : ℝ} {ht : 0 < t}
  {x y : UnitTorus} {A H : Hamiltonian}
open Decay

def principal (a : RealAxis.HeatSymbol) (d : Kinetic) (w : ℝ) (ht : 0 < t) (x : UnitTorus) :=
  diagonal a d (w^2) (physicalHeatDomain ht x)

structure Sources (a : RealAxis.HeatSymbol) (d : Kinetic) (w : ℝ) (ht : 0 < t)
    (C γ : ℝ) : Prop where
  size : 0 < C
  rate : 0 < γ
  heat : ∀ x : UnitTorus, ‖physicalHeatVector ht x‖ ≤ C*w⁻¹^2
  base : ∀ x, ‖principal a d w ht x‖ ≤ C*w⁻¹^4
  short : ∀ x R, 0 ≤ R → Close (physicalHeatVector ht x) x (R*w)
    (C*w⁻¹^2*Real.exp (-(γ*R)))
  baseClose : ∀ x R, 0 ≤ R → Close (principal a d w ht x) x (R*w)
    (C*w⁻¹^4*Real.exp (-(γ*R)))

def response (a : RealAxis.HeatSymbol) (d : Kinetic) (w δ : ℝ) (ht : 0 < t)
    (x y : UnitTorus) (R : ℝ) (A : Hamiltonian) : ℝ :=
  if R*w ≤ dist x y then 0 else
    w^6 * (w^2 * polarized a A w δ (testing (48*(R*w)) x)
      (principal a d w ht x) (principal a d w ht y) -
      (⟪physicalHeatVector ht x,principal a d w ht y⟫_ℂ).re)

theorem response.zero (h : R*w ≤ dist x y) : response a d w δ ht x y R A = 0 :=
  if_pos h

theorem response.measurable {Z : Type} [MeasurableSpace Z] (b : Sample Z) :
    Measurable (fun z => response a d w δ ht x y R (b.A z)) := by
  by_cases h : R*w ≤ dist x y
  · simp only [response,if_pos h]
    exact measurable_const
  simp only [response,if_neg h]
  exact measurable_const.mul ((measurable_const.mul
    (polarized.measurable b x _)).sub measurable_const)

theorem response.congr (hh : ∀ u : UnitTorusDomain, Screen.Supported u (testing (48*(R*w)) x) →
    Screen.form A u = Screen.form H u) :
    response a d w δ ht x y R A = response a d w δ ht x y R H := by
  unfold response
  rw [polarized.congr hh]

theorem Sources.amplitude (p : Sources a d w ht C γ) (hw : 0 < w) (hd : 0 < δ) :
    |response a d w δ ht x y R A| ≤ C^2/δ + C^2 := by
  unfold response
  split
  · rw [abs_zero]
    positivity
  rw [abs_mul,abs_of_pos (pow_pos hw 6)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hw.le 6)).trans ?_
  rw [abs_mul,abs_of_pos (pow_pos hw 2)]
  have he := (Complex.abs_re_le_norm ⟪physicalHeatVector ht x,principal a d w ht y⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul (p.heat x) (p.base y)
      (norm_nonneg _) ((norm_nonneg _).trans (p.heat x))))
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (polarized.bound hd (p.base x) (p.base y)) (sq_nonneg _)) he) (pow_nonneg hw.le 6)).trans_eq ?_
  field_simp
  ring

def readingCost (δ C κ : ℝ) := 8*((Real.exp (1+κ)+1)*C)^2/δ

theorem Sources.inside (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p : Medium a d (w^2) δ) (hp : p.Localize κ) (hR : 0 ≤ R)
    (hy : dist x y < R*w) :
    |w^6*(physicalHeatSmoothedKernel ht p.effective (x,y)).re -
       response a d w δ ht x y R (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype)| ≤
      readingCost δ C κ * Real.exp (-(min κ γ*R)) := by
  let S := testing (48*(R*w)) x
  let f := principal a d w ht x
  let g := principal a d w ht y
  let H := d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype
  let ψ := shell x w κ (48*(R*w))
  let E := Real.exp (-(min κ γ*R))
  let M := (Real.exp (1+κ)+1)*(C*w⁻¹^4)*E
  have h₁ : ‖Decay.weight ψ f‖ ≤ M := Close.shell_bound hw hu hk hR
    ((dist_self x).trans_le (mul_nonneg hR hw.le)) (b.base x) (b.baseClose _ _ hR)
  have h₂ : ‖Decay.weight ψ g‖ ≤ M := Close.shell_bound hw hu hk hR hy.le
    (b.base y) (b.baseClose _ _ hR)
  let ε := 2*(2*M)^2/δ
  have he : 0 ≤ ε := by unfold ε; positivity
  have hp₁ : Local.Ritz a H (w^2) ε S Set.univ (f+g) := by
    apply hp x (48*(R*w))
    rw [map_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
        ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) 2) (by norm_num)) hd.le
  have hp₂ : Local.Ritz a H (w^2) ε S Set.univ (f-g) := by
    apply hp x (48*(R*w))
    rw [map_sub]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) 2) (by norm_num)) hd.le
  have h₃ := p.polarize hd he hp₁ hp₂
  have hf : physicalHeatSmoothedKernel ht p.effective (x,y) =
      ⟪p.step.R f - physicalHeatVector ht x,g⟫_ℂ := by
    have hh := p.formula (physicalHeatDomain ht x) (physicalHeatDomain ht y)
    rw [p.solve] at hh
    exact hh
  rw [response,if_neg (not_le.mpr hy),hf,inner_sub_left,Complex.sub_re]
  change |w^6*((⟪p.step.R f,g⟫_ℂ).re - (⟪physicalHeatVector ht x,g⟫_ℂ).re) -
    w^6*(w^2*polarized a H w δ S f g - (⟪physicalHeatVector ht x,g⟫_ℂ).re)| ≤ _
  rw [show ∀ a b c : ℝ, w^6*(a-b)-w^6*(w^2*c-b) = w^8*(a/w^2-c) from
    fun a b c => by field_simp; ring,abs_mul,abs_of_pos (pow_pos hw 8)]
  refine (mul_le_mul_of_nonneg_left h₃ (pow_nonneg hw.le 8)).trans ?_
  have h₄ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (le_min hk.le b.rate.le) hR))
  have h₅ : 0 ≤ readingCost δ C κ := by unfold readingCost; positivity
  refine le_trans (b := readingCost δ C κ*E^2) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_pos _).le h₄ (by decide)) h₅)
  unfold readingCost ε M
  field_simp
  ring


theorem Close.inner {s d₀ E F : ℝ} {f g : UnitTorusL2}
    (h : Close f x s E) (h' : Close g y d₀ F) (hd : s + d₀ < dist x y) :
    ‖⟪f,g⟫_ℂ‖ ≤ E*‖g‖ + ‖f‖*F := by
  obtain ⟨u,hu,hu',he⟩ := h
  obtain ⟨v,hv,_,hf⟩ := h'
  have heq : ⟪f,g⟫_ℂ = ⟪f-u,g⟫_ℂ + ⟪u,g-v⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,hu.disjoint hv hd,sub_zero,sub_add_cancel]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul hu' hf (norm_nonneg _) (norm_nonneg _))))

theorem Medium.Localize.close {p : Medium a d (w^2) δ} (hp : p.Localize κ)
    (hd : 0 < δ) {f : UnitTorusL2} {E : ℝ}
    (hf : ‖Decay.weight (shell x w κ R) f‖ ≤ E) :
    Close (p.step.R f) x R (w^2*(2*E/δ)) := by
  have he := (norm_nonneg _).trans hf
  have h : 2*‖Decay.weight (shell x w κ R) f‖^2/δ ≤ δ*(2*E/δ)^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
    rw [div_pow, ← mul_div_assoc, sq δ, mul_div_mul_left _ _ hd.ne']
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg E]) hd.le
  obtain ⟨u,hu,he'⟩ := p.step.near hd (by positivity) (hp x R f h)
  exact close_of_inside (show Inside (u : UnitTorusL2) x R from hu)
    ((norm_sub_rev _ _).le.trans he')

def longCost (δ C κ : ℝ) :=
  (2*(Real.exp (1+κ)+1)*C/δ + C/δ + 2*C)*C

theorem Sources.outside (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p : Medium a d (w^2) δ) (hp : p.Localize κ) (hR : 0 < R)
    (hy : R*w ≤ dist x y) :
    w^6*‖physicalHeatSmoothedKernel ht p.effective (x,y)‖ ≤
      longCost δ C κ * Real.exp (-(min κ γ*(R/64))) := by
  let T := R/64
  let E := Real.exp (-(min κ γ*T))
  let M := (Real.exp (1+κ)+1)*(C*w⁻¹^4)*E
  let f := principal a d w ht x
  let g := principal a d w ht y
  let u := physicalHeatVector ht x
  have hT : 0 ≤ T := by unfold T; positivity
  have hE : 0 < E := Real.exp_pos _
  have hC := b.size
  have hM : 0 < M := by unfold M; positivity
  have hh : ‖Decay.weight (shell x w κ (48*(T*w))) f‖ ≤ M :=
    Close.shell_bound hw hu hk hT ((dist_self x).trans_le (mul_nonneg hT hw.le))
      (b.base x) (b.baseClose _ _ hT)
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right κ γ) hT))
  have hg : Close g y (T*w) (C*w⁻¹^4*E) := by
    obtain ⟨v,hv,hv',he'⟩ := b.baseClose y T hT
    exact ⟨v,hv,hv',he'.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩
  have hu' : Close u x (T*w) (C*w⁻¹^2*E) := by
    obtain ⟨v,hv,hv',he'⟩ := b.short x T hT
    exact ⟨v,hv,hv',he'.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩
  have hr : ‖p.step.R f‖ ≤ (w^2/δ)*(C*w⁻¹^4) := (p.step.R.le_opNorm _).trans
    (mul_le_mul (p.R_norm hd) (b.base x) (norm_nonneg _) (by positivity))
  have hsep : 48*(T*w) + T*w < dist x y := by
    unfold T
    linarith only [hy,mul_pos hR hw]
  have hsep' : T*w + T*w < dist x y := by
    unfold T
    linarith only [hy,mul_pos hR hw]
  have ha := ((hp.close hd hh).inner hg hsep).trans
    (add_le_add (mul_le_mul_of_nonneg_left (b.base y) (by positivity))
      (mul_le_mul_of_nonneg_right hr (by positivity)))
  have hb := (hu'.inner hg hsep').trans
    (add_le_add (mul_le_mul_of_nonneg_left (b.base y) (by positivity))
      (mul_le_mul_of_nonneg_right (b.heat x) (by positivity)))
  have hf : physicalHeatSmoothedKernel ht p.effective (x,y) =
      ⟪p.step.R f-u,g⟫_ℂ := by
    have hh := p.formula (physicalHeatDomain ht x) (physicalHeatDomain ht y)
    rw [p.solve] at hh
    exact hh
  rw [hf,inner_sub_left]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha hb))
    (pow_nonneg hw.le 6)).trans_eq ?_
  unfold longCost M E T
  field_simp
  ring


def entryCost (δ C κ : ℝ) :=
  max (C^2/δ+C^2) (max (readingCost δ C κ) (longCost δ C κ))

def decayRate (β γ κ : ℝ) := min (β/8) (min κ γ/64)

theorem decayRate_pos {β : ℝ} (hb : 0 < β) (hg : 0 < γ) (hk : 0 < κ) :
    0 < decayRate β γ κ := by unfold decayRate; positivity

theorem Sources.range (b : Sources a d w ht C γ) (hw : 0 < w)
    (hd : 0 < δ) (p : Medium a d (w^2) δ) :
    w^6*‖physicalHeatSmoothedKernel ht p.effective (x,y)‖ ≤ C^2/δ+C^2 := by
  let f := principal a d w ht x
  let g := principal a d w ht y
  have hc := b.size
  have hr : ‖p.step.R f‖ ≤ (w^2/δ)*(C*w⁻¹^4) := (p.step.R.le_opNorm _).trans
    (mul_le_mul (p.R_norm hd) (b.base x) (norm_nonneg _) (by positivity))
  have hf : physicalHeatSmoothedKernel ht p.effective (x,y) =
      ⟪p.step.R f-physicalHeatVector ht x,g⟫_ℂ := by
    have hh := p.formula (physicalHeatDomain ht x) (physicalHeatDomain ht y)
    rw [p.solve] at hh
    exact hh
  rw [hf]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul
    ((norm_sub_le _ _).trans (add_le_add hr (b.heat x))) (b.base y) (norm_nonneg _)
      (by positivity))) (pow_nonneg hw.le 6)).trans_eq ?_
  field_simp
  ring

theorem Sources.approx {β : ℝ} (b : Sources a d w ht C γ)
    (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ) (p : Medium a d (w^2) δ)
    (hp : p.Localize κ) (hR : 0 < R)
    (hreal : ((physicalHeatSmoothedKernel ht p.effective (x,y)).re:ℂ) =
      physicalHeatSmoothedKernel ht p.effective (x,y))
    (h : ∀ u : UnitTorusDomain, Screen.Supported u (testing (48*(R*w)) x) →
      Screen.form (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype) u = Screen.form H u) :
    ‖(w:ℂ)^6*physicalHeatSmoothedKernel ht p.effective (x,y) -
      (response a d w δ ht x y R H : ℂ)‖ ≤ entryCost δ C κ*Real.exp (-(decayRate β γ κ*R)) := by
  have hc := b.size
  have h₀ : decayRate β γ κ ≤ min κ γ/64 := min_le_right _ _
  rcases le_or_gt (R*w) (dist x y) with hy|hy
  · rw [response.zero hy,Complex.ofReal_zero,sub_zero,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg hw.le]
    refine (b.outside hw hu hd hk p hp hR hy).trans
      (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_)
    · linarith only [mul_le_mul_of_nonneg_right h₀ hR.le]
    · unfold entryCost
      positivity
  rw [← hreal,← response.congr h,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (b.inside hw hu hd hk p hp hR.le hy).trans
    (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (h₀.trans (by linarith only [lt_min hk b.rate])) hR.le)))
      (Real.exp_pos _).le (by unfold entryCost; positivity))

end Critical.Shield.Alarm

