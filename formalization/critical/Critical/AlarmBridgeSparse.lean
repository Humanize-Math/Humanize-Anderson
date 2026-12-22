import Critical.AlarmBridgeTape

/-! A deviation bound on the actual prefix suffices. Other meshes,
including meshes with a different final layer, never enter the
two-mass mask estimate. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeSparseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 255000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

open scoped ContinuousMap
local instance alarmBridgeSparseBorelMeasure : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance alarmBridgeSparseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def margin := b.p.i.y*Real.sqrt b.p.G.det/b.p.i.length - 1

def tested (c : ℝ) := priorSafe (b.courseAt c) P b.r.k

theorem point (h : b.tested c) (hk : k < b.r.k) (y : UnitTorus) :
    (Seed.product P : Measure (ℕ → Ω)).real {z | b.mask c k z y ≠ 0} ≤
      Seed.deviation b.p.i b.margin (micro (2+1) B b.p.i) (b.r.t (k+1)) := by
  let d := original W φ b.p.i B c b.p.kinetic
  let u := (b.r.tiles k).label y
  have he := b.mask_probability c c k y {p | p.1 ≠ 0}
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  refine he.le.trans ((measureReal_mono ?_).trans
    ((measureReal_mono (m.alarms W b.r (Readout.reference b.p) b.start.good.2.1.1 d k u)).trans
      ((h k hk).safe u)))
  intro z hz
  exact ⟨y,rfl,hz⟩

def rows (c v a : ℝ) :=
  m.RowControl W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p) c v N a

theorem small_energy (norms : Collar.normalized m) (hm : |b.margin| ≤ 2*β/1000)
    (hn : 1 ≤ N) (hs : 4 ≤ β*N) {a : ℝ} (ha : 0 ≤ a)
    (hc : |c| ≤ 2*Real.exp (2*N)) (hv : |v| ≤ 2*Real.exp (2*N))
    (h₁ : b.tested c) (h₂ : b.tested v) (he : b.rows c v a)
    (hk : k < b.r.k) :
    let μ : Measure (ℕ → Ω) := Seed.product P
    Integrable (fun z => maskEnergy (b.mask v k z) (b.mask c k z)) μ ∧
      (∫ z, maskEnergy (b.mask v k z) (b.mask c k z) ∂μ) ≤
        (b.r.t (k+1)*(N^a*Real.exp (-(β/4)*N))*|v-c|)^2 := by
  intro μ
  have hU := switch_exists.choose_spec
  have hh := m.decision_uniform W φ b.p.i b.r b.p.kinetic b.start.good.2.1.1 (Along.cube b.p)
    b.start.hl b.start.hb b.fit rfl b.principal b.start.good norms
    (point_mass b.p.size.length hc) (point_mass b.p.size.length hv) hU.1.le hU.2
    b.start.high b.start.offset hn k hk
  let R := b.r.t (k+1)*N^a*|v-c|
  have hg (y : UnitTorus) :
      μ.real {z | R < |b.mask v k z y - b.mask c k z y|} ≤ Real.exp (-m.badRate*N) := by
    have hu : MeasurableSet {p : ℝ × ℝ | R < |p.1 - p.2|} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).abs
    exact (b.mask_probability v c k y _ hu).le.trans (he k hk y)
  have hd := sparse_energy (b.mask_measurable v k) (b.mask_measurable c k)
    (b.point h₂ hk) (b.point h₁ hk) hg (fun z => hh (restore W z))
  exact ⟨hd.1,hd.2.trans (sparse_loss _ _ _ q.beta ha hn le_rfl hs
    (deviation_small b.r k hk b.start.hl b.start.hb b.start.high b.start.offset hm))⟩

end MassRay
end Critical.Shield.Method.Vary

