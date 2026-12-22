import Critical.SpatialKernelProbe

/-! Compactness of the correction, applied both to a varying strong
probe and to the genuine inverse on the pre-insertion sample. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 225000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

variable {Y : ℕ → Contact (Space Ω) β} {X : ℕ → UnitTorus} {ξ : Coordinates 4}
  {ρ : ℕ → ℝ}

structure MovingSlots (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (ρ : ℕ → ℝ)
    (Y : ℕ → Contact (Space Ω) β) (τ : ℝ) : Prop where
  matrices : Matrices v
  frozen : ∀ n, Frozen (v n).p (v n).j (ρ n) (Y n)
  lower : ∀ n, (v n).time ≤ 4*(Y n).S
  upper : ∀ n, (Y n).S ≤ (v n).time
  temperature : 1/16 ≤ τ
  ratio : Tendsto (fun n => (Y n).S/(v n).time) atTop (𝓝 (4*τ))

namespace MovingSlots
variable (a : MovingSlots v ρ Y τ)
include a

theorem positive : 0 < τ := lt_of_lt_of_le (by norm_num) a.temperature

def slotCorrection (hp : 0 < τ) (f : EuclideanRealL2) :=
  rareEuclideanCorrection (mul_pos (by norm_num : (0:ℝ) < 4) hp) f -
    rareEuclideanCorrection zero_lt_one f

theorem correct {V : ℕ → UnitTorusL2}
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hv : ApproxLift (windows v z) V f) :
    ApproxLift (windows v z) (fun n => changeTerm (Y n) (v n).time (V n))
      (slotCorrection a.positive f) := by
  obtain ⟨G,hG,hg,ha⟩ := a.matrices
  have ht n : 0 < (v n).time := (v n).p.r.pos _
  have hx : Tendsto (fun n => (v n).time / (v n).time) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (div_self (ht n).ne').symm)
  have hc := hv.scaled hp hG hg ha (fun n => (Y n).positive) a.lower
    (mul_pos (by norm_num : (0:ℝ)<4) a.positive) a.ratio
  have hd := hv.scaled hp hG hg ha ht (fun n => show (v n).time ≤ 4*(v n).time by
    linarith only [ht n]) zero_lt_one hx
  simp_rw [changeTerm,show ∀ n, (Y n).a = (v n).p.a from fun n => (a.frozen n).symbol]
  exact hc.sub hd

theorem inverse (s : TestingScale (windows v z))
    (hr : ∀ n, (v n).p.Origin Wn φ L B) (r : Series v z) (f : EuclideanRealL2) :
    ApproxLift (windows v z) (fun n => changeTerm (Y n) (v n).time ((r.track n).u 0 f))
      (slotCorrection a.positive (r.R 0 f)) := by
  have hc : ApproxLift (windows v z) (fun n =>
      (v n).time • Screen.corr (v n).p.a (Y n).S ((r.track n).u 0 f))
      (rareEuclideanCorrection (mul_pos (by norm_num : (0:ℝ)<4) a.positive) (r.R 0 f)) :=
    r.compact hr a.matrices s 0 f (fun n => (Y n).positive) _ a.ratio
  have hd : ApproxLift (windows v z) (fun n =>
      (v n).time • Screen.corr (v n).p.a (v n).time ((r.track n).u 0 f))
      (rareEuclideanCorrection zero_lt_one (r.R 0 f)) :=
    r.compact hr a.matrices s 0 f (s := fun n => (v n).time)
      (fun n => (v n).p.r.pos _) zero_lt_one r.current
  simp_rw [changeTerm,show ∀ n, (Y n).a = (v n).p.a from fun n => (a.frozen n).symbol]
  exact hc.sub hd

theorem solution (ht : TalentiSharpSobolev4) (h : FlatLimit r)
    (s : TestingScale (windows v z)) (hr : ∀ n, (v n).p.Origin Wn φ L B)
    (p : Point.High.Probe τ ξ)
    (ha : ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P)
    (hb : ApproxLift (windows v z) (fun n => freeVector (Y n) (v n).time (X n)) p.K) :
    Tendsto (fun n => response (Y n) (z n) (v n).time (X n) -
      ((r.track n).u 0 p.P : UnitTorusL2)) atTop (𝓝 0) := by
  have hx := a.inverse s hr r p.P
  rw [h.heat ht a.positive p] at hx
  have hh := hx.sub (a.correct s.period hb)
  rw [sub_self] at hh
  unfold ApproxLift at ha hh
  simp only [map_zero,sub_zero] at hh
  have hc := (ha.norm.add hh.norm).const_mul β⁻¹
  rw [norm_zero,add_zero,mul_zero] at hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hc)
  exact (a.frozen n).response_bound (a.upper n) (r.track n) (X n) p.P

theorem load (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (p : Point.High.Probe τ ξ)
    (ha : ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P)
    (hb : ApproxLift (windows v z) (fun n => freeVector (Y n) (v n).time (X n)) p.K) :
    ApproxLift (windows v z) (fun n => loadVector (Y n) (v n).time (X n))
      (p.P + slotCorrection a.positive p.K) := by
  simpa only [adapted,sub_add_cancel] using ha.add (a.correct hp hb)

end MovingSlots

end Critical.Shield.Spatial
