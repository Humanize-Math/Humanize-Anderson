import PaperAlignment.EarlierPanelGap
import PaperAlignment.EarlierPanelDecay
import PaperAlignment.EarlierPanelBill

/-! Uniform separation of the actual earlier panel, in the current block's units. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {d} {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X




open Tangent.Match
theorem earlier_panel_separation (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), Regime C N θ → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {i k} (hk : k < Tangent.Radii.count N A θ) (hi : i ≤ k)
        (hp : d.Panel (hi.trans hk.le) X) {y Z Y : ℝ}, 30 ≤ Z → 1 ≤ Y →
        Tangent.Radii.radius N A θ k ≤ Real.exp y →
        Real.exp y / Tangent.Radii.radius N A θ i ≤ Y →
        Tangent.Radii.radius N A θ i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z →
        ∀ (p : PT) {m₀ : ℝ}, m₀*Real.exp y ≤ dist p.1 p.2 →
        Bound ν₀ 128 (hp.paired p (Real.exp y) κ)
          (radialCost (half_pos hκ)*(Real.exp y)^4*
            (Real.exp (-(κ/6*(m₀-1)))*(Y*d.paperMajor X H k/scaling w A (Tangent.Radii.radius N A θ 0) X))) := by
  obtain ⟨γ,hγ,c,hc,h⟩ := paper_crude_separation W φ m B family (by decide : 0 < 128)
  filter_upwards [h,eventually_ge_atTop (10:ℝ),eventually_ge_atTop ((c+1+κ/6)/(2*γ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hf hN hg hlog
  intro A θ M C s w d hr ha hv X H hX hs i k hk hi hp y Z Y hZ hY hl hu hb p m₀ hd
  have hh := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have he := hi.trans hk.le
  refine earlier_pair_separation hp.joint (fun u => hp.read_height u hk.le hh hY hl hu)
    p (Real.exp_pos _) hκ hd ?_
  intro hm u hdu
  have hA := hN.trans d.fit.low
  have hγ' : c+1+κ/6 ≤ 2*γ*A := (div_le_iff₀' (by positivity : 0 < 2*γ)).mp (hg.trans d.fit.low)
  obtain ⟨h₁,h₂⟩ := earlier_panel_gap hA hZ hm (d.fit.pos he).le hb
  have ht := (d.level_le hk (hi.trans k.le_succ) hr).trans_lt (d.restart_level_open hk)
  let a := s.scheduled d.fit d.small he
  have hR := hf d ha hv X hX hs he ht a.arc u _ h₁
    (by rw [Real.exp_log (d.fit.pos he)]; exact h₂.trans hdu)
  have hσ := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  refine (hp.read_from_row u hR.2).mono ?_
  rw [←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hσ.le
  have h₃ := earlier_panel_exponent hc hκ (by linarith only [hA]) hm hγ'
  have h₄ := d.floor_le_paperMajor hk.le X hh hlog
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₃) hh).trans ?_
  rw [Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₄.trans (le_mul_of_one_le_left
    ((mul_nonneg (Real.exp_pos _).le hh).trans h₄) hY)) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary