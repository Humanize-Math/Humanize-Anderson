import PaperAlignment.EarlierPanelSeparation
import PaperAlignment.EarlierDriftLocal

/-! Pull back crude localization at the old site to any fixed positive number of observation radii. -/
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
open Alarm.OffBall Shot

theorem earlier_drift_boundary_height (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ J C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {i k} (hk : k < Tangent.Radii.count N A θ) (hi : i ≤ k)
        {y Z Y : ℝ}, 30 ≤ Z → 1 ≤ Y →
        Tangent.Radii.radius N A θ k ≤ Real.exp y →
        Real.exp y / Tangent.Radii.radius N A θ i ≤ Y →
        Tangent.Radii.radius N A θ i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z →
        ∀ (p : PT) {m₀ U : ℝ}, 1 ≤ m₀ → m₀*Real.exp y ≤ U →
        let b := d.site (hi.trans hk.le)
        let T := d.current (hi.trans hk.le) (hi.trans hk.le) X
        let S := d.room.self_of_nhds.safe (level s N θ i)
        let W₀ (z : (ℕ → Ω) × (ℕ → Ω)) := tapered (ν₂) (earlierPairFee p (Real.exp y) κ)
          (fun u => ‖Reading.report b.positive (T z.1-T z.2) u‖ /
            (scaling w A (Tangent.Radii.radius N A θ 0) X))
        Bound ((twins W (testing U p.1)).restrict (S ×ˢ S)) 128 W₀
          (radialCost (half_pos hκ)*(Real.exp y)^4*
            (Real.exp (-(κ/6*m₀))*(2*(Y*d.paperMajor X H k)/(scaling w A (Tangent.Radii.radius N A θ 0) X)))) := by
  obtain ⟨γ,hγ,h⟩ := earlier_linear_locality W φ m B family (by decide : 0 < 128)
  obtain ⟨D,hD,h⟩ := h |M|
  filter_upwards [h,eventually_ge_atTop (10:ℝ),eventually_ge_atTop D,
    eventually_ge_atTop (κ/6/(2*γ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hf hN hD₀ hg hlog
  intro A θ J C s w d hr ha hv X H hX hs i k hk hi y Z Y hZ hY hl hu hb p m₀ U hm hU b T S W₀
  have hh := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have he := hi.trans hk.le
  let a := s.scheduled d.fit d.small he
  have hmid := d.earlier_major_scale (X:=X) he hk.le hh hY hl hu
  have h₀' := (d.charge_le_paperMajor he X hh).trans hmid
  refine d.earlier_drift_local he X p (Real.exp_pos _) hκ (zero_le_one.trans hm) ?_ ?_
  · intro u a'
    have hh := d.entry_128 he X u
    rw [d.reading_charge i he] at hh
    rw [show d.rowEntry he X a'.bound a'.arc u = d.sampleEntry he X u from funext (d.rowEntry_block he X a' u)]
    exact hh.mono h₀'
  intro u hdu a'
  have hA := hN.trans d.fit.low
  obtain ⟨h₁,h₂⟩ := earlier_panel_gap hA hZ hm (d.fit.pos he).le hb
  have ht := (d.level_le hk (hi.trans k.le_succ) hr).trans_lt (d.restart_level_open hk)
  have hD' : D*A ≤ m₀*(2*A^2) := le_trans (by nlinarith only [hA,hD₀.trans d.fit.low]) h₁
  have hlog' : -A ≤ Real.log (Tangent.Radii.radius N A θ i) := (Real.le_log_iff_exp_le
    (d.fit.pos he)).mpr ((d.origin_radius_lower hlog).trans (d.fit.site_le hr (Nat.zero_le _) he))
  obtain ⟨V,hV,hv⟩ := hf d le_rfl hr ha hv X hX hs he ht a.arc hlog' (fun j hj => by
    rw [Real.exp_log (d.fit.pos he)]
    exact d.fit.site_le hr hj.le he) u _ hD' k hk.le
  rw [Real.exp_log (d.fit.pos he)] at hV
  refine ⟨V,hV.mono (rawInfo_mono ?_) le_rfl,(hv _ (by decide)).mono ?_⟩
  · intro x hx
    refine (dist_triangle x u.1 p.1).trans ?_
    have ht : dist x u.1 ≤ m₀*(2*A^2)*Tangent.Radii.radius N A θ i := hx
    linarith only [ht,hdu,h₂,hU]
  have hγ' : κ/6 ≤ (2*γ)*A := (div_le_iff₀' (by positivity : 0 < 2*γ)).mp (hg.trans d.fit.low)
  have hy : κ/6 ≤ (2*γ)*A^2 := hγ'.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [hA]) (by positivity))
  refine mul_le_mul ?_ (le_mul_of_one_le_left ((d.charge_nn hk.le X).trans
    (d.charge_le_paperMajor hk.le X hh)) hY) ((d.charge_nn hk.le X).trans
      (d.charge_le_paperMajor hk.le X hh)) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hy (zero_le_one.trans hm)]

end Board
end Gauge
end Critical.Shield.Method.Vary