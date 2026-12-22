import Critical.MeterFaceAgreement
import Critical.RollingMean

/-! For fixed physical parameters the observable uses one field
for the whole integer strip. The equality here holds before integration. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def scanField (g : Gauge W φ m B A) (M : ℝ) (x : State) (t : ℝ) :=
  courseField (g.rolling M x) (g.grid.firstFace t) t

theorem scan_agree (g : Gauge W φ m B A)
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊)
    (hj : j < (v.sample x).r.k) (ha : t ∈ (v.sample x).r.arc j) :
    (v.sample x).r.firstFace t < (v.sample x).r.k ∧
    t ∈ (v.sample x).r.arc ((v.sample x).r.firstFace t) ∧
    g.scanField M x t = courseField (v.sample x) ((v.sample x).r.firstFace t) t := by
  let b := v.sample x
  let a := g.rolling M x
  have hh : Sync a b := g.rolling_sync v x hl he
  have hx := (b.r.logPoint_mono (Nat.zero_le _)).trans ha.1
  have hy := ha.2.trans (b.r.log_terminal _)
  have ht : t ≤ a.r.logPoint a.r.k := by
    rw [final_radius] at hy ⊢
    exact hy.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))
  obtain ⟨eq,hp⟩ := b.r.first_match a.r hh.start.symm hx hy ht
  refine ⟨(b.r.first_le ha.2).trans_lt hj,(b.r.first_spec hx hy).2,?_⟩
  change courseField a (a.r.firstFace t) t = courseField b (b.r.firstFace t) t
  rw [← eq,courseField,courseField,hh.symbol,hh.phase _ (fun l h => (hp l h).symm)]

theorem scan_same (g : Gauge W φ m B A)
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊)
    (hj : j < (v.sample x).r.k) (ha : t ∈ (v.sample x).r.arc j) :
    v.scanField M x t = g.scanField M x t :=
  (scan_agree (v:=v) v le_rfl rfl hj ha).2.2.trans (scan_agree (v:=v) g hl he hj ha).2.2.symm

def scanMean (g : Gauge W φ m B A) (M : ℝ) (x : State) (t : ℝ) (k : Grid 4) :=
  ∫ z, TwoLoop.Physical.obs k (g.scanField M x t z) ∂supply P

def scanMatrix (g : Gauge W φ m B A) (M : ℝ) (x : State) (t : ℝ) :=
  Trajectory.Body.G x + TwoLoop.Physical.matrix (g.scanMean M x t)

def scanVar (g : Gauge W φ m B A) (M : ℝ) (x : State) (t : ℝ) :=
  ProbabilityTheory.variance (Alarm.Kernel.constant (g.scanField M x t)) (supply P)

def scanClock (g : Gauge W φ m B A) (M : ℝ) (x : State) (t : ℝ) :=
  Real.sqrt (g.scanMatrix M x t).det / (TwoLoop.Return.d₀ * g.scanVar M x t)

theorem scan_first (g : Gauge W φ m B A)
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊)
    (hj : j < (v.sample x).r.k) (ha : t ∈ (v.sample x).r.arc j) :
    let i := (v.sample x).r.firstFace t
    g.scanMatrix M x t = v.observedMatrix x i t ∧
    g.scanVar M x t = v.observedVar x i t ∧
    g.scanClock M x t = v.observedClock x i t := by
  intro i
  have hh := (scan_agree (v:=v) g hl he hj ha).2.2
  have hm : g.scanMean M x t = v.observedMean x i t := by
    funext k
    unfold scanMean observedMean
    rw [hh]
  have h₁ : g.scanMatrix M x t = v.observedMatrix x i t := by
    rw [scanMatrix,observedMatrix,hm]
  have h₂ : g.scanVar M x t = v.observedVar x i t := by
    rw [scanVar,observedVar,hh]
  refine ⟨h₁,h₂,?_⟩
  rw [scanClock,h₁,h₂,observed_identity,observedVar]

end Gauge
end Critical.Shield.Method.Vary
