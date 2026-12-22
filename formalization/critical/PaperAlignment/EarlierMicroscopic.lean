import PaperAlignment.EarlierInner

/-! Microscopic agreement for the actual bare operator and its jet. -/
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


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

private theorem field_agrees {f g : Gauge.Field}
    (h : ∀ u, dist u x ≤ R/5 → f u = g u)
    (v : UnitTorusDomain) (hv : Screen.Supported v (testing (R/5) x)) :
    multiplication f (v:UV) = multiplication g (v:UV) := by
  change torusMultiplication f (v:UV) = torusMultiplication g (v:UV)
  apply Lp.ext
  filter_upwards [hv, torusMultiplication_coe f (v:UV),torusMultiplication_coe g (v:UV)]
    with u hu hf hg
  rw [hf,hg]
  by_cases hh : u ∈ testing (R/5) x
  · rw [h u hh]
  · rw [hu hh,mul_zero,mul_zero]

def InitialMatch (h : s.Room w) (x : UnitTorus) (R : ℝ) (z z' : ℕ → Ω) :=
  ∀ u, dist u x ≤ R/5 → h.noise z u = h.noise z' u ∧
    s.surface z (h.indexScale,h.indexScale) u =
      s.surface z' (h.indexScale,h.indexScale) u

variable {h : s.Room w}

theorem InitialMatch.raw_response (hm : InitialMatch h x R z z') (V : Input) :
    EarlierOn x R (h.initialJet V s.surface z' - h.initialJet V s.surface z) 0 := by
  apply EarlierOn.zero_of_equal
  apply field_agrees
  intro u hu
  obtain ⟨h₁,h₂⟩ := hm u hu
  simp only [ContinuousMap.sub_apply,rawJet,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    retain_apply,h₁,h₂]

theorem InitialMatch.base (hm : InitialMatch h x R z z') :
    EarlierOn x R (h.roughAt z' - h.roughAt z) 0 := by
  apply EarlierOn.zero_of_equal
  intro v hv
  rw [roughAt,roughAt,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply]
  congr 1
  refine field_agrees ?_ v hv
  intro u hu
  rw [h.raw_apply,h.raw_apply,(hm u hu).1]

def maskCharge (h : s.Room w) (x : UnitTorus) (R : ℝ) (z z' : ℕ → Ω) (j : ℕ) :=
  innerCharge s x R (Finset.range j) (fun l => h.mask l z) (fun l => h.mask l z')

theorem InitialMatch.potential (hm : InitialMatch h x R z z')
    (hz : h.Dry z) (hz' : h.Dry z') (j : ℕ) :
    EarlierOn x R (s.potentialAt j w z'-s.potentialAt j w z) (maskCharge h x R z z' j) := by
  rw [h.split_potential j z' hz',h.split_potential j z hz,add_sub_add_comm,add_sub_add_left_eq_sub]
  have hh := EarlierOn.plus (show EarlierOn x R (h.earlier j z'-h.earlier j z)
    (maskCharge h x R z z' j) from innerCharge_test) hm.base
  rw [add_zero] at hh
  exact hh

def firstCharge (x : UnitTorus) (R y : ℝ) (z z' : ℕ → Ω) (V : Input) :=
  innerCharge s x R (Finset.Ico 0 (s.grid.firstFace y)) (d.firstInsert V z) (d.firstInsert V z')

theorem first_test (hm : InitialMatch (h₀) x R z z') (V : Input) (y : ℝ) :
    EarlierOn x R (d.firstVariation y V z' - d.firstVariation y V z)
      (d.firstCharge x R y z z' V) := by
  rw [firstVariation,firstVariation,add_sub_add_comm]
  have hh := (hm.raw_response V).plus (innerCharge_test (s:=s)
    (Q:=d.firstInsert V z) (U:=d.firstInsert V z') (D:=Finset.Ico 0 (s.grid.firstFace y)))
  rw [zero_add] at hh
  exact hh

end Board
end Gauge
end Critical.Shield.Method.Vary