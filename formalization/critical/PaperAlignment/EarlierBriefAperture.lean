import PaperAlignment.EarlierBriefSlot
import Critical.TangentSlotRanged
/-! Genuine short heat source estimates at the linear cutoff radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance briefApertureShellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2500000
set_option Elab.async false

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay


theorem brief_slot_shell (hd : 0 < δ) (hB : 0 ≤ B) {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = τ*w^2 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ x : UnitTorus,
      let f := physicalHeatVector ht x
      ‖f‖ ≤ C*w⁻¹^2 ∧ ‖p.step.R f‖ ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) ∧
          ‖p.step.R f - (u:UnitTorusL2)‖ ≤ C*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail τ τ := diagonal_tail hτ _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources hτ
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let D := 2*(Real.exp (1+κ)+1)*C/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C+C/δ+D,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p hp x f
  have h₁ : τ*w^2 = t := ht'.symm
  have h₂ : 4*t ≤ 1 := by linarith only [ht',mul_le_mul_of_nonneg_right huτ (sq_nonneg w),pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hn : ‖f‖ ≤ C*w⁻¹^2 := he.heat x
  have hd' := p.R_norm hd
  refine ⟨hn.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hD,div_pos hC hd]) (by positivity)),
    (p.step.R.le_opNorm _).trans ((mul_le_mul hd' hn (norm_nonneg _) (by positivity)).trans ?_),?_⟩
  · rw [show w^2/δ*(C*w⁻¹^2) = C/δ by field_simp; ring]
    linarith only [hC,hD]
  intro R hR
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm
    ((dist_self x).trans_le (mul_nonneg hm hw.le)) (he.heat x) (he.short x _ hm)
  obtain ⟨u,h₃,h₄⟩ := (hl hw hu hπ hG p hp).domain hd hh
  rw [show 48*(R/48*w) = R*w by ring] at h₃
  refine ⟨u,h₃,h₄.trans ?_⟩
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  refine le_trans (b := D*Real.exp (-(min κ γ/48*R))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le)
  unfold D
  field_simp
  ring

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefApertureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source

local notation "τ₀" => s.grid.logPoint (j+1)


open Shot

/-- Control both tagged ends of the differentiated resolvent by actual
heat sources.  The unbounded kinetic derivative is costed in the graph norm. -/
theorem brief_linear_aperture {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) (q : Plan β) (Ω : Type) [MeasurableSpace Ω] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      Board.ReadySwitch s → ∀ u : ℝ, A ≤ u → 7*A ≤ γ*u → 9*(256*(u/32769*Real.exp y)) ≤ 1 →
      BriefSlot (h.contact hj hy) hτ (u/32769*Real.exp y) (Real.exp A^21)
        (Real.exp (-(γ*u))) := by
  obtain ⟨C,κ,hC,hκ,h₀⟩ := Alarm.brief_slot_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost) hτ huτ
  refine ⟨κ/2/32769,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Rings.ringGain),
    eventually_ge_atTop (32769:ℝ)]
    with A ha hd hg ha₀ P W φ B m s w h j hj y hy hr u hu hlinear hlim
  let a := h.contact hj hy
  let b := Real.exp y
  let r := u/32769*b
  have ha₁ : 1 ≤ u/32769 := (one_le_div (by norm_num : (0:ℝ) < 32769)).mpr
    (ha₀.trans hu)
  have hu0 : 0 ≤ u := s.pos.le.trans hu
  have hxp : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr s.pos.le
  have hxp' : 12 ≤ Real.exp A^7 :=
    (show 12 ≤ Real.exp A by linarith only [hr.1,Real.add_one_le_exp A]).trans
      (le_self_pow₀ hxp (by decide))
  have hpos : 0 < b := Real.exp_pos _
  have hb' : a.S = b^2 := by change time (-y) = _;rw [time,neg_neg]
  have hl : a.S ≤ 1 := by
    refine hb'.trans_le (pow_le_one₀ hpos.le ?_)
    have hlim' : 9*(256*r) ≤ 1 := hlim
    have hh : b ≤ r := le_mul_of_one_le_left hpos.le ha₁
    linarith only [hlim',hh]
  have hh : b ≤ r := le_mul_of_one_le_left hpos.le ha₁
  have hr' : 0 < r := hpos.trans_le hh
  have hshort : 9*(256*r) ≤ 1 := hlim
  have hsmall : Spatial.Small b := ⟨hpos,by linarith only [hh,hshort],by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four hpos.le,hh,hshort]⟩
  have hs : a.S⁻¹ ≤ Real.exp A^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact (hr.2.2 h hj hy).start
  have ht := hs.trans (pow_le_pow_right₀ hxp (by decide : 6 ≤ 7))
  have hV (z : ℕ → Ω) : ‖a.b.V z‖ ≤ Real.exp A^7 := by
    exact (hr.2.2 h hj hy).bare z
  have hp := pow_le_pow_right₀ hxp (by decide : 7 ≤ 21)
  refine ⟨hl,ht.trans hp,hr',hshort,one_le_pow₀ hxp,(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),?_,
    hg.trans (le_self_pow₀ hxp (by decide)),fun z => (hV z).trans hp,?_,?_⟩
  · have hin : a.S ≤ r^2 := hb'.trans_le (pow_le_pow_left₀ hpos.le hh 2)
    rw [← one_div]
    exact (one_div_le_one_div_of_le a.positive hin).trans (by rw [one_div]; exact ht.trans hp)
  · intro z
    exact (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right hl q.beta.le).trans
      (hd.trans (le_self_pow₀ hxp (by decide))))

  intro z x
  have he := h₀ hsmall.pos hsmall.unit hsmall.pi (mul_pos hτ a.positive)
    (by rw [hb']) h.cube (a.medium h.cube z rfl hb') (h.prior_prepared hj hy hpos hb' z) x
  have hF : ‖Reading.shortPulse a hτ x‖ ≤ Real.exp A^7 := by
    refine he.1.trans ?_
    rw [inv_pow,←hb']
    exact (mul_le_mul ha hs (inv_nonneg.mpr a.positive.le) (Real.exp_pos _).le).trans_eq (by ring)
  have hG : ‖a.G z (Reading.shortPulse a hτ x)‖ ≤ Real.exp A^7 :=
    he.2.1.trans (ha.trans (le_self_pow₀ hxp (by decide)))
  have hQ : Real.exp A^7 ≤ (Real.exp A^7)^3 := le_self_pow₀ (one_le_pow₀ hxp) (by decide)
  obtain ⟨v,hv,hm⟩ := he.2.2 _ (show 0 ≤ u/32769 by positivity)
  rw [show Real.exp A^21 = (Real.exp A^7)^3 by ring]
  refine ⟨hF.trans hQ,hG.trans hQ,slot_graph a hxp' (hV z) ht hF hG,v,hv,hm.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [hlinear,s.pos]

#print axioms brief_linear_aperture
end Room
end Gauge
end Critical.Shield.Method.Vary
end
