import PaperAlignment.PowerLensMildSides
import PaperAlignment.EarlierTrialBudget
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildBoundsiEarlierTrialBudget4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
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
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}

variable {σ : ℝ} (hσ : 0 < σ)
def MildMotionBounds (E : Set (ℕ → Ω)) (κ γ K₀ : ℝ) :=
  ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
  ∀ j < endIndex, rad j ≤ obsR → ∀ u : PT,
    Capped ((ν₀).restrict E) 128 (d.mildReport e hσ j X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR))*d.motionHeight X H j (obsR) κ 1) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      m₀/2*obsR + motionWindow M N θ * rad j ≤ R →
      Capped ((twins W (testing R u.1)).restrict (E ×ˢ E)) 128
        (fun z => d.mildReport e hσ j X u z.1 - d.mildReport e hσ j X u z.2)
        (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2))

theorem mild_motion_bounds (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hE : MeasurableSet E)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MildMotionTwin hσ e E γ K₀)
    (hb : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H) :
    d.MildMotionBounds e hσ E κ γ K₀ := by
  intro X H hX j hj hs u
  have hp : d.MotionPaid hj X H := fun {_} hr => hb X hX hj hr
  refine ⟨d.mild_motion_off e hσ hj hu hk hg hE ha hp u,?_⟩
  intro m₀ R hm hδ hr hn
  have ht' := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (obs) ≤ RealAxis.HeatSymbol.time (-y) at ht'
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht'
  have heq : Real.sqrt ((obsR)^2) = obsR := Real.sqrt_sq (Real.exp_pos _).le
  have h₀' := ((d.fit.site_le h (Nat.zero_le j) hj.le).trans hs).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀' ht'
  rw [heq] at h₁
  refine d.mild_motion_close e hσ hj hu hk hg hγ hγ' hN ha ha' hp u h ht hl hm hn ?_
    Measure.restrict_le_self (ae_restrict_mem (hE.prod hE))
  linarith only [h₁,hr,mul_le_mul_of_nonneg_right hδ (Real.exp_pos y).le]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildIntervalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
def MildMotionInterval (i k : ℕ) (X : TangentV) (H κ γ K₀ : ℝ) :=
  let S := (h₀).safe (obs)
  ∀ u : PT,
    Capped ((ν₀).restrict S) 128 (d.shortAnnularEntry hσ e i k X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR)) *
        (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 1) + Real.exp (-K₀*A)*H) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      (∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) →
      Capped ((twins W (testing R u.1)).restrict (S ×ˢ S)) 128
        (fun z => d.shortAnnularEntry hσ e i k X u z.1 - d.shortAnnularEntry hσ e i k X u z.2)
        (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*
          (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 2)) + Real.exp (-K₀*A)*H)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildIntervalCapiEarlierTrialBudget5Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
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
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}
variable {σ : ℝ} (hσ : 0 < σ)
open private earlier_interval_cap from PaperAlignment.EarlierTrialBudget
theorem mild_motion_interval (hk : k ≤ endIndex)
    (hK : 6*(K₀+2) ≤ historyExponent m) (hE : MeasurableSet E)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hc : d.MildMotionBounds e hσ ((h₀).safe (obs) ∩ Eᶜ) κ γ K₀)
    (hX : TrialBudget s w (r₀) X H)
    (hs : ∀ j ∈ Finset.Ico i k, rad j ≤ obsR)
    (hZ : ∀ u : PT, Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X u)
      (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    d.MildMotionInterval e hσ i k X H κ γ K₀ := by
  let S := (h₀).safe (obs)
  intro u
  have hA : 1 ≤ A := by linarith only [s.large]
  have hH := hX.nn
  have hS : MeasurableSet S := (h₀).safe_meas e.bound
  have hh (j) (hj : j ∈ Finset.Ico i k) := hc X hX j
    ((Finset.mem_Ico.mp hj).2.trans_le hk) (hs j hj) u
  constructor
  · apply earlier_motion_discard hA hH hK hE hS hp (hZ u)
    rw [Finset.mul_sum]
    exact earlier_interval_cap (Finset.Ico i k) (V:=fun j => d.mildReport e hσ j X u)
      (fun j hj => (hh j hj).1)
  intro m₀ R hm hφ hr hn
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  apply earlier_motion_discard_twin hA hH hK hE hS hp (hZ u)
    (Twin.first ν₀ hU) (Twin.second ν₀ hU)
  rw [Finset.mul_sum,Finset.mul_sum]
  have hz := earlier_interval_cap (Finset.Ico i k)
    (V:=fun j (z : (ℕ → Ω) × (ℕ → Ω)) => d.mildReport e hσ j X u z.1 - d.mildReport e hσ j X u z.2)
    (B:=fun j => 2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2))
    (fun j hj => (hh j hj).2 m₀ R hm hφ hr (hn j hj))
  exact hz.major (.of_forall fun z => by rw [Finset.sum_sub_distrib]; exact le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildReadingsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}




set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
def MildMotionReadings (i k : ℕ) (X : TangentV) (H κ γ K₀ : ℝ) :=
  ∀ u : PT,
    Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (d.shortAnnularEntry hσ e i k X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR)) *
        (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 1) + Real.exp (-K₀*A)*H) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      (∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) →
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R u.1)).space] Y ∧
        Bound ((ν₀).restrict ((h₀).safe (obs))) 128
          (fun z => d.shortAnnularEntry hσ e i k X u z - Y z)
          (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*
            (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 2) + 6*(Real.exp (-K₀*A)*H)))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildReadiEarlierTrialBudget6Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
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
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_readings (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hE : MeasurableSet E)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (ha : d.MildMotionGradient e hσ ((h₀).safe (obs) ∩ Eᶜ) κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MildMotionTwin hσ e ((h₀).safe (obs) ∩ Eᶜ) γ K₀)
    (hb : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H)
    (hX : TrialBudget s w (r₀) X H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hs : (r₀) ≤ obsR) (hi : i ≤ k) (hk' : k ≤ endIndex)
    (hr : ∀ j ∈ Finset.Ico i k, rad j ≤ obsR)
    (hZ : ∀ u : PT, Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X u)
      (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    d.MildMotionReadings e hσ i k X H κ γ K₀ := by
  intro u
  have hS := (h₀).safe_meas e.bound
  have hz : AEStronglyMeasurable (d.shortAnnularEntry hσ e i k X u) ((ν₀).restrict ((h₀).safe (obs))) :=
    (((d.shortRow_measured hσ hk' X e.bound e.arc u).mono_measure Measure.restrict_le_self).sub
      ((d.shortRow_measured hσ (hi.trans hk') X e.bound e.arc u).mono_measure Measure.restrict_le_self)).congr
        (ae_restrict_of_ae (d.shortAnnularEntry_eq hσ e hi hk' X u).symm)
  constructor
  · have hc := d.mild_motion_bounds e hσ hu hk hg hγ hγ' hN hw he h ht hl
      (hS.inter hE.compl) ha ha' hb
    exact ((d.mild_motion_interval e hσ hk' hK hE hp hc hX hr hZ u).1).bound hz
  intro m₀ R hm hδ hr' hn
  refine earlier_near_recover (hm:=(OffBall.rawInfo W (testing R u.1)).le)
    (by linarith only [s.large] : 1 ≤ A) hX.nn hK hE hS hp (hZ u) hz ?_
  exact d.mild_motion_sides_interval e hσ hu hk hg hγ hγ' hN hw he h ht hl ha ha'
    (fun {_} hj {_} h => hb X hX hj h) hs hk' u hm hδ hr' hn

end Board
end Gauge
end Critical.Shield.Method.Vary
end

