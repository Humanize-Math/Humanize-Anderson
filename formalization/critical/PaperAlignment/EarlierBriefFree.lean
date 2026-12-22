import PaperAlignment.EarlierBriefLeg

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance briefFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option Elab.async false
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)

variable {τ : ℝ} (hτ : 0 < τ)

def briefChilled (x : UnitTorus) (z : Z) :=
  shortNormal a hτ x - (a.a.L a.s - b.a.L b.s) (a.G z (shortNormal a hτ x))

theorem brief_chilled_eq (ha : b.a = a.a) (x : UnitTorus) (z : Z) :
    briefChilled a b hτ x z = Alarm.Thermal.briefFree hτ a.a (-a.s) (-b.s) a.base x (a.G z (shortNormal a hτ x)) := by
  have he : shortNormal a hτ x = Alarm.Thermal.briefPulse hτ (-a.s) a.base x := rfl
  rw [briefChilled,←a.corr_eq,←b.corr_eq,ha,Alarm.Thermal.briefFree,← he]
  rfl

theorem brief_chilled_price (hτ' : τ ≤ 1/100) {B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (a b : Contact Y δ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Alarm.Thermal.Slender (-a.s) → b.S ≤ τ*a.S →
      ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, Board.LocalLeg (warm_pos b.positive)
        (briefChilled a b hτ x z) x (Real.exp (-a.s)) κ (C/b.S^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Alarm.short_warm_shell hd hB hτ hτ'
  obtain ⟨C,κ,hC,hκ,hf⟩ := Alarm.Thermal.brief_free_leg hτ hτ' hD.le hγ
  refine ⟨C,κ,hC,hκ,?_⟩
  intro Y _ a b G hG ha hb hs ht z hp x
  let p := a.medium hG z ha (show a.S = Real.exp (-a.s)^2 from rfl)
  have hu : a.S ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have ht' := Tangent.Reading.base_lower a hu
  have h₀ := h (Real.exp_pos _) hs.1 hs.2 (mul_pos hτ a.positive) rfl hG p hp a.base_pos ht' x
  have hr : Alarm.Thermal.Profile (a.G z (shortNormal a hτ x)) x (Real.exp (-a.s)) (D/a.S) γ := by
    rw [show D/a.S = D*(Real.exp (-a.s))⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp (-a.s)) from hu) hu'
  rw [brief_chilled_eq a b hτ hb,ha]
  exact hf (s:=-b.s) hs ht hG a.base_pos ht' hr

theorem brief_returned_chilled (x : UnitTorus) (z : Z) :
    returned a b z (shortNormal a hτ x) = briefChilled a b hτ x z -
      (a.b.V z - b.b.V z) (a.G z (shortNormal a hτ x)) := by
  rw [returned,increment,ContinuousLinearMap.add_apply,briefChilled]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot



/-! Physical returned columns for a common positive heat ratio on both sides. -/



namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000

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



structure BriefRule (q : Plan β) {τ : ℝ} (hτ : 0 < τ) where
  L : ℝ
  κ : ℝ
  γ : ℝ
  hL : 0 < L
  hκ : 0 < κ
  hγ : 0 < γ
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
        (cost*Real.exp (-(γ*A^2))) (free y z)

theorem brief_return (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/100) :
    Nonempty (BriefRule q hτ) := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := lens_compact_pulse q hτ hτ'
  obtain ⟨F,ε,hF,hε,hw⟩ := brief_chilled_price hτ hτ' q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  let L := |q.setup.loss.K*q.setup.M|
  let κ := min ε (δ/68)
  let γ := min (δ/4) (1/12800)
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : 34*κ ≤ δ/2 := by linarith only [show κ ≤ δ/68 from min_le_right _ _]
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ δ/4 := min_le_left _ _
  have hγ₀ : γ ≤ 1/12800 := min_le_right _ _
  have hl : 0 ≤ L := abs_nonneg _
  let M := 1+F+9*ShellPrice δ L C
  have hc : 0 ≤ ShellPrice δ L C := by unfold ShellPrice; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨⟨M,κ,γ,hM,hk,hγ,?_⟩⟩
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
  have hs' : Alarm.Thermal.Slender (-a.s) := by change Alarm.Thermal.Slender (-(-t));rwa [neg_neg]
  have hv' : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost := by
    change Decay.Prepared (a.b.V z) (Real.exp (-(-t))) heatCost
    rw [neg_neg]
    exact h.prior_prepared hj ht hr (by change time (-t) = _;rw [time,neg_neg]) z
  have hw' := hw a b h.cube rfl rfl hs' hb z hv' y
  rw [show -a.s = t from neg_neg _] at hw'
  have hh := (leg z hv).total hr hs.1 hk.le (by linarith only [hk',hδ] : 34*κ ≤ δ)
      (input z y).2 ha (by linarith only [hγ',hδ] : γ ≤ δ/2) hγ₀
      (h:=0) (fun hh => (lt_irrefl _ hh).elim)
  rw [show ShellGain δ 0 = 1 by simp [ShellGain],mul_one,mul_assoc 9 (A^2),
    ShellPrice.scale] at hh
  change ShellBill _ _ _ _ _ _ (returned a b z (shortNormal a hτ y))
  rw [brief_returned_chilled]
  exact ShellBill.merge_base ha hF hc (show F+9*ShellPrice δ L C ≤ M by unfold M; linarith)
    (Real.exp_pos _).le (trim_leg hr hs.1 (show κ ≤ ε from min_le_left _ _) le_rfl hw') hh

#print axioms brief_return
end Gauge.Room
end Critical.Shield.Method.Vary
end