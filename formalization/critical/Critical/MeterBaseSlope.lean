import Critical.MeterProbeLimit

/-! A bounded-test representation of the physical derivative. The
quotient is formed on the potential only. The kinetic insertion and
the two inverse legs are taken at the moving base point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseQuotientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
open LinearFlow.Meter Tangent
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)
local notation "j₀" => g.grid.firstFace y
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)



variable (v : Input) (k : Grid 4)

def potentialSlope (g : Gauge W φ m B A) (y : ℝ) (v : Input) (a : Input × ℝ) (z : ℕ → Ω) :=
  a.2⁻¹ • (g.potentialAt (g.grid.firstFace y) (a.1 + a.2 • v) z -
    g.potentialAt (g.grid.firstFace y) a.1 z)

open Classical in
def baseSlope (a : Input × ℝ) (z : ℕ → Ω) :=
  if h : g.Room a.1 then p.speedMode h v (potentialSlope g y v a) k z else 0

theorem baseSlope_meas (a : Input × ℝ) :
    AEStronglyMeasurable (p.baseSlope v k a) ν₀ := by
  by_cases hh : g.Room a.1
  · have hb : StronglyMeasurable (hh.contact p.bound p.arc).b.V := by
      have hh' := g.potential_meas (j₀) a.1
      rw [funext (hh.potential (j₀))] at hh'
      exact hh'
    have hG := (green_meas _ hb).aestronglyMeasurable (μ:=ν₀)
    have hI := (insertion_meas _ hb v.2.1).aestronglyMeasurable (μ:=ν₀)
    have hD : AEStronglyMeasurable (potentialSlope g y v a) ν₀ :=
      (((g.potential_meas (j₀) (a.1+a.2 • v)).sub (g.potential_meas (j₀) a.1)).const_smul
        a.2⁻¹).aestronglyMeasurable
    have hT : AEStronglyMeasurable (p.terminal hh v (potentialSlope g y v a)) ν₀ :=
      (hG.mul (hI.add (hD.mul hG))).const_smul
        ((-((hh.contact p.bound p.arc).base^2)⁻¹ : ℝ):ℂ)
    have he (z) : p.baseSlope v k a z = p.modeFactor hh k *
        obs k (p.terminal hh v (potentialSlope g y v a) z) := by
      rw [baseSlope,dif_pos hh,speed_eq]
    rw [funext he]
    exact ((obs k).continuous.comp_aestronglyMeasurable hT).const_mul _
  have he (z) : p.baseSlope v k a z = 0 := by rw [baseSlope,dif_neg hh]
  rw [funext he]
  exact aestronglyMeasurable_const

theorem baseSlope_limit (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), Tendsto (fun n => p.baseSlope v k (a n) z) atTop
      (𝓝 (p.actualMode h v k z)) := by
  have hb : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha
  have hc := continuous_seq p.bound hw hb
  have hd := path_differential v hw g.surface_coupled p.bound
    ((ae_restrict_mem (h.safe_meas p.bound)).mono fun _ hz => h.safe_good hz)
  filter_upwards [hd a ha,ae_restrict_of_ae hc] with z hz ht
  obtain ⟨hl,hr⟩ := p.vector_continuity z k hw hb ht v.2.1
  have he : Continuous (fun t : UnitTorusOperator × UnitTorusL2 => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  have hu := (he.tendsto _).comp (hz.prodMk_nhds hl)
  have hi := Complex.continuous_re.continuousAt.tendsto.comp
    ((hr.add hu).inner (𝕜 := ℂ) hl)
  have hm := (((ref_continuous h k y).tendsto.comp hb).pow 2).neg.mul hi
  simp only [Function.comp_def,p.baseVector_eq z k h] at hm
  refine hm.congr' ?_
  filter_upwards [hb.eventually hw] with n hn
  rw [baseSlope,dif_pos hn,p.baseVector_eq z k hn]
  rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
