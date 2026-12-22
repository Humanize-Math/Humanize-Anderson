import PaperAlignment.EarlierBriefFree

/-! Simultaneous constants for the actual heat legs over all observation radii. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
open Shot Shot.Thermal Shot.Backheat Board RealAxis.HeatSymbol



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}




/-- Exponential comparison for the actual heat-weighted columns at scale t.
The prefactor tracks the local L² size of the column and is independent of
the microscopic potentials. -/
theorem brief_twin_columns (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/100) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      let a := h.contact hl ht
      ‖a.G z (shortNormal a hτ y) - a.G z' (shortNormal a hτ y)‖ ≤
        C*(Real.exp t)⁻¹^2*Real.exp (-(γ*(R/Real.exp t))) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.short_twin_shell q.beta hc hτ hτ'
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx z z' he a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  let p := a.medium h.cube z rfl hy
  let p' := a.medium h.cube z' rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have h₂ : Decay.Prepared p'.U r heatCost := h.prior_prepared hl ht hr hy z'
  let ρ := R/5/r
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hxy : dist x y ≤ ρ/48*r := by
    refine hx.trans_eq ?_
    unfold ρ
    field_simp
    ring
  have hh (u : UnitTorusDomain) (hu : Screen.Supported u (testing (ρ*r) x)) :
      p.U (u:H) = p'.U (u:H) := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  rw [show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 (mul_pos hτ a.positive) (by rw [hy]) h.cube p p' h₁ h₂
    a.base_pos (hy.symm.trans_le hb') hρ hxy hh

open Alarm.Thermal
private theorem brief_local_time {s t : ℝ} {hs : 0 < s} {ht : 0 < t} {f : H}
    {x : UnitTorus} {r κ D : ℝ} (he : s = t) (h : Board.LocalLeg hs f x r κ D) :
    Board.LocalLeg ht f x r κ D := by
  cases he
  exact h

/-- Removing the earlier heat from the free returned columns preserves
exponential localization of their difference. -/
theorem brief_twin_chilled (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/100) :
    ∃ C κ γ : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      Board.LocalLeg (warm_pos b.positive) (briefChilled a b hτ y z - briefChilled a b hτ y z')
        y (Real.exp t) κ (C*Real.exp (-(γ*(R/Real.exp t)))/b.S^2) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := brief_twin_columns q hτ hτ'
  obtain ⟨D,η,hD,hη,hp⟩ := Alarm.short_warm_shell q.beta hc hτ hτ'
  obtain ⟨T,κ,hT,hκ,hk⟩ := shifted_free (half_pos hη)
  refine ⟨T*(2*D+C),κ,γ/2,by positivity,hκ,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs x y R hR hx z z' he a b hba
  have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  have hb : b.S = Real.exp u^2 := by change time (-u) = _;rw [time,neg_neg]
  let E := Real.exp (-(γ/2*(R/Real.exp t)))
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let v (z : ℕ → Ω) := a.G z (shortNormal a hτ y)
  have h₁ (z : ℕ → Ω) : Alarm.Thermal.Profile (v z) y (Real.exp t) (D/radiusTime t) η := by
    have hu : a.S ≤ 1 := hy.trans_le (pow_le_one₀ (Real.exp_pos _).le hs.1)
    have h₀ := hp (Real.exp_pos _) hs.1 hs.2 (mul_pos hτ a.positive) (by rw [hy])
      h.cube (a.medium h.cube z rfl hy) (h.prior_prepared hl ht (Real.exp_pos _) hy z)
        a.base_pos (hy.symm.trans_le (Tangent.Reading.base_lower a hu)) y
    rw [show D/radiusTime t = D*(Real.exp t)⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) y (R*Real.exp t) from hu) hu'
  have h₂ : ‖v z - v z'‖ ≤ C/radiusTime t * E^2 := by
    refine (hf h hl ht hs hR hx he).trans_eq ?_
    unfold E
    rw [sq (Real.exp (-(γ/2*(R/Real.exp t)))),←Real.exp_add,
      show -(γ/2*(R/Real.exp t)) + -(γ/2*(R/Real.exp t)) = -(γ*(R/Real.exp t)) by ring,
      inv_pow,div_eq_mul_inv C]
    rfl
  have hh := (h₁ z).twin_sub (h₁ z') (Real.exp_pos _).le he'
    (div_nonneg hC.le (by unfold radiusTime;positivity)) h₂
  rw [show (2*(D/radiusTime t)+C/radiusTime t)*E = (2*D+C)*E/radiusTime t by ring] at hh
  have hh' : 4*radiusTime u ≤ radiusTime t := by rw [hy,hb] at hba; exact hba
  have h₃ := hk hs hh' h.cube hh
  rw [←mul_assoc T] at h₃
  rw [brief_chilled_eq a b hτ rfl,brief_chilled_eq a b hτ rfl,
    show -a.s = t from neg_neg _,show -b.s = u from neg_neg _]
  have h₄ : radiusTime u = b.S := by rw [hb];rfl
  have hp' : 0 < b.S/16 := warm_pos b.positive
  have he' := brief_local_time (ht := hp') (congrArg (· / 16) h₄) h₃
  rw [h₄] at he'
  rw [briefFree,briefFree,sub_sub_sub_cancel_left]
  rw [Alarm.Thermal.free,Alarm.Thermal.free,sub_sub_sub_cancel_left] at he'
  exact he'

theorem brief_chosen_legs (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/100) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      let a := h.contact hl ht
      let b := h.contact hi hu
      b.S ≤ τ*a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (briefChilled a b hτ y z) y (Real.exp t) κ (C/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (briefChilled a b hτ y z - briefChilled a b hτ y z')
        y (Real.exp t) κ (C/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t)))) := by
  obtain ⟨C,κ,γ,hC,hκ,hγ,hp⟩ := brief_twin_chilled q hτ hτ'
  obtain ⟨D,η,hD,hη,hq⟩ := Shot.brief_chilled_price hτ hτ' q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  let c := min κ (min γ η)
  refine ⟨C+D,c,by positivity,by unfold c;positivity,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs a b hba
  have hr := Real.exp_pos t
  have he : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  constructor
  · intro y z
    have hg : Slender (-a.s) := by change Slender (-(-t));rwa [neg_neg]
    have hv : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost := by
      change Decay.Prepared (a.b.V z) (Real.exp (-(-t))) heatCost
      rw [neg_neg]
      exact h.prior_prepared hl ht hr he z
    have hf := hq a b h.cube rfl rfl hg hba z hv y
    rw [show -a.s = t from neg_neg _] at hf
    exact trim_leg hr hs.1 ((min_le_right _ _).trans (min_le_right _ _))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg _)) hf
  intro x y R hR hx z z' hz
  refine trim_leg hr hs.1 (min_le_left _ _) ?_ (hp h hi hl hu ht hs hR hx hz (by linarith only [hba,mul_le_mul_of_nonneg_right hτ' a.positive.le,a.positive]))
  rw [mul_div_right_comm]
  have hc : c/3000 ≤ γ := by
    have hcc : c ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact mul_le_mul (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (sq_nonneg _))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))))
    (by positivity) (by positivity)



structure BriefFullRule (q : Plan β) {τ : ℝ} (hτ : 0 < τ) where
  L : ℝ
  κ : ℝ
  γ : ℝ
  α : ℝ
  hL : 0 < L
  hκ : 0 < κ
  hγ : 0 < γ
  hα : 0 < α
  solve : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      b.S ≤ τ*a.S →
      let cost := L*A^3/b.S^2
      let free := fun (y : UnitTorus) (z : ℕ → Ω) => returned a b z (shortNormal a hτ y)
      ∀ (y : UnitTorus) (z : ℕ → Ω),
      h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ cost
        (cost*Real.exp (-(γ*A^2))) (free y z) ∧
      ∀ {x : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ z' : ℕ → Ω, h.Vacant z' y (A^2*Real.exp t) (2*(b.S/16)) i j →
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt j w z (v:H) = s.potentialAt j w z' (v:H)) →
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt i w z (v:H) = s.potentialAt i w z' (v:H)) →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ (cost*Real.exp (-(α*(R/Real.exp t))))
        (cost*Real.exp (-(γ*A^2))) (free y z - free y z')

theorem brief_full_rule (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/100) :
    Nonempty (BriefFullRule q hτ) := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := lens_compact_pulse q hτ hτ'
  obtain ⟨D,η,hD,hη,hg⟩ := brief_twin_columns q hτ hτ'
  obtain ⟨F,ε,hF,hε,hw⟩ := brief_chosen_legs q hτ hτ'
  let L := |q.setup.loss.K*q.setup.M|
  let κ := min ε (δ/68)
  let γ := min (δ/4) (1/12800)
  let α := min (ε/3000) (min (η/2) (δ/20))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : 34*κ ≤ δ/2 := by linarith only [show κ ≤ δ/68 from min_le_right _ _]
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ δ/4 := min_le_left _ _
  have hγ₀ : γ ≤ 1/12800 := min_le_right _ _
  have hα : 0 < α := by unfold α; positivity
  have hl : 0 ≤ L := abs_nonneg _
  let M := 1+F+9*(ShellPrice δ L C + TwinPrice δ L C D)
  have hc : 0 ≤ ShellPrice δ L C := by unfold ShellPrice; positivity
  have hd : 0 ≤ TwinPrice δ L C D := by unfold TwinPrice ShellPrice; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨⟨M,κ,γ,α,hM,hk,hγ,hα,?_⟩⟩
  intro Ω _ P W φ B A m s w h i j hi hj u t hu ht ha hs b a hb cost free y z hv
  have hp := b.positive
  have hba : b.S ≤ a.S := hb.trans (mul_le_of_le_one_left a.positive.le (hτ'.trans (by norm_num)))
  have hr := Real.exp_pos t
  have hR : Real.sqrt (s.grid.t j) ≤ Real.exp t := by
    have hu' := (s.grid.onArc hj ht).before
    change s.grid.t j ≤ time (-t) at hu'
    rw [time,neg_neg] at hu'
    exact Real.sqrt_le_iff.mpr ⟨hr.le,hu'⟩
  have leg (z : ℕ → Ω) (hV : h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j) :
      PatchLeg (warm_pos b.positive) y (Real.exp t) A (L*A/b.S) (a.b.V z-b.b.V z) := by
    have hh := h.exact_patch (warm_pos b.positive) hi hj hR hV (patch_price h (hi.trans hj) hu hj)
    rw [h.potential,h.potential] at hh
    exact hh
  have input := hf h hj ht hs hp hba
  have hw' := hw h (hi.trans hj) hj hu ht hs hb
  constructor
  · have hh := (leg z hv).total hr hs.1 hk.le (by linarith only [hk',hδ] : 34*κ ≤ δ)
      (input z y).2 ha (by linarith only [hγ',hδ] : γ ≤ δ/2) hγ₀
      (h:=0) (fun hh => (lt_irrefl _ hh).elim)
    rw [show ShellGain δ 0 = 1 by simp [ShellGain],mul_one,mul_assoc 9 (A^2),
      ShellPrice.scale] at hh
    change ShellBill _ _ _ _ _ _ (returned a b z (shortNormal a hτ y))
    rw [brief_returned_chilled]
    exact ShellBill.merge_base ha hF hc (show F+9*ShellPrice δ L C ≤ M by unfold M; linarith only [hd])
      (Real.exp_pos _).le (trim_leg hr hs.1 (show κ ≤ ε from min_le_left _ _) le_rfl (hw'.1 y z)) hh
  intro x R hR₀ hx z' hv' hj' hi'
  have hg' := hg h hj ht hs hR₀ hx hj'
  have h₀ : D*(Real.exp t)⁻¹^2 ≤ D/b.S := by
    have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hD.le hp (hba.trans_eq hy)
  have h₁ := hg'.trans (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)
  have h₃ : α ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : α ≤ δ/20 := (min_le_right _ _).trans (min_le_right _ _)
  have hrr : 0 ≤ R/Real.exp t := by positivity
  have hh := (leg z hv).pair (leg z' hv') hr hs.1 hk.le hk' (input z y).2 (input z' y).2
    ha hγ' hγ₀ (div_nonneg hD.le hp.le) hrr hη.le h₃ h₄ h₁ (by
      intro v hV
      have hh := testing_shift hr hR₀ hx hV
      have hh₀ := hj' v hh
      have hh₁ := hi' v hh
      rw [h.potential,h.potential] at hh₀ hh₁
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
      exact congrArg₂ (·-·) hh₀ hh₁)
  rw [mul_assoc 9 (A^2),TwinPrice.scale] at hh
  have he : Real.exp (-(ε/3000*(R/Real.exp t))) ≤ Real.exp (-(α*(R/Real.exp t))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hrr))
  have hw₀ := trim_leg hr hs.1 (show κ ≤ ε from min_le_left _ _)
    (mul_le_mul_of_nonneg_left he (div_nonneg hF (sq_nonneg b.S))) (hw'.2 hR₀ hx hj')
  change ShellBill _ _ _ _ _ _ (returned a b z (shortNormal a hτ y) - returned a b z' (shortNormal a hτ y))
  rw [brief_returned_chilled,brief_returned_chilled,sub_sub_sub_comm]
  exact ShellBill.merge ha hF hd (show F+9*TwinPrice δ L C D ≤ M by unfold M;linarith only [hc])
    (Real.exp_pos _).le (Real.exp_pos _).le hw₀ hh

def BriefFullRule.single {τ : ℝ} {hτ : 0 < τ} (g : BriefFullRule q hτ) : BriefRule q hτ where
  L := g.L
  κ := g.κ
  γ := g.γ
  hL := g.hL
  hκ := g.hκ
  hγ := g.hγ
  solve := by
    intro Ω _ P W φ B A m s w h i j hi hj u t hu ht ha hs b a hb cost free y z hv
    exact (g.solve h hi hj hu ht ha hs hb y z hv).1

#print axioms brief_full_rule
end Gauge.Room
end Critical.Shield.Method.Vary
end