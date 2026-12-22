import PaperAlignment.PowerLensMildReadings
import PaperAlignment.EarlierBriefRemoteDef
import PaperAlignment.EarlierTrialMotion
import PaperAlignment.PowerLensUniformMotion
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





variable {η Z α : ℝ}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
def MildMotionFull (i k l : ℕ) (X : TangentV) (H κ η Z K₀ : ℝ) :=
  ∀ (u : PT) (m₀ : ℝ), 0 ≤ m₀ →
    (m₀*obsR ≤ dist u.1 u.2 → Bound ((ν₀).restrict ((h₀).safe (obs))) 128
      (d.shortAnnularEntry hσ e i k X u) (d.motionAmount X H κ η Z K₀ m₀ l)) ∧
    ∀ R : ℝ, m₀*obsR ≤ R →
      (motionBoundary φ m ≤ m₀ → ∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) →
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R u.1)).space] Y ∧
        Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (fun z => d.shortAnnularEntry hσ e i k X u z - Y z)
          (d.motionAmount X H κ η Z K₀ m₀ l)

theorem mild_motion_all_distances
    (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hH : 0 ≤ H) (hN : 1 ≤ Real.log N) (hZ : 0 ≤ Z)
    (hs : rad l ≤ obsR) (hr : ∀ j ∈ Finset.Ico i k, obsR / rad j ≤ N^Z)
    (hg : 0 < γ) (hη : 0 < η) (hκ : η ≤ κ) (hα : η ≤ α) (hγ : η ≤ γ/256)
    (hD : 16 ≤ D) (hD' : η ≤ 1/D) (hK : 0 ≤ K₀)
    (h : d.MildMotionReadings e hσ i k X H κ γ K₀) (h' : d.MildMotionRemote hσ e i k X H D α) :
    d.MildMotionFull e hσ i k l X H κ η Z K₀ := by
  intro u m₀ hm
  let T := motionBoundary φ m
  have ht : 4 ≤ T := le_max_left _ _
  let Y := (1+motionPolynomial N θ Z κ)*d.paperMajor X H l
  let v := Real.exp (-K₀*A)*H
  let w := Real.exp (-(η*(m₀-T)))
  have hb : 0 ≤ motionPolynomial N θ Z κ := by
    have := d.fit.power
    have := zero_lt_one.trans d.fit.positive
    have := packing_nonneg (κ/2)
    unfold motionPolynomial
    positivity
  have hu := (d.charge_nn hl X).trans (d.charge_le_paperMajor hl X hH)
  have hy : d.paperMajor X H l ≤ Y :=
    le_mul_of_one_le_left hu (le_add_of_nonneg_right hb)
  have hy' := hu.trans hy
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have h₀' : 0 ≤ w*Y := mul_nonneg hw hy'
  have ha (δ : ℝ) (hδ : δ ≤ 2) :
      ∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ δ ≤ Y :=
    (d.earlier_motion_budget hk hl hH hN hZ hδ hs hr).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hu)
  have hd (hr : η*(m₀-T) ≤ κ*(dist u.1 u.2/obsR)) :
      Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (d.shortAnnularEntry hσ e i k X u)
        (d.motionAmount X H κ η Z K₀ m₀ l) := by
    have hz : Real.exp (-κ*(dist u.1 u.2/obsR)) ≤ w := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg hr)
    refine (h u).1.mono ?_
    have hc := (mul_le_mul_of_nonneg_left (ha 1 (by norm_num)) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hz hy')
    change _ + v ≤ 2*(w*Y+6*v)
    linarith only [hc,hv,h₀']
  have hk' := hη.trans_le hκ
  have he : η*(m₀-T) ≤ η*m₀ := mul_le_mul_of_nonneg_left
    (sub_le_self _ (by linarith only [ht])) hη.le
  constructor
  · intro hx
    exact hd (he.trans (mul_le_mul hκ ((le_div_iff₀ (Real.exp_pos _)).mpr hx) hm hk'.le))
  intro R hR hn
  by_cases hm' : m₀ ≤ T
  · refine ⟨fun _ => 0,measurable_const,?_⟩
    simp only [sub_zero]
    exact hd ((mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr hm')).trans
      (mul_nonneg hk'.le (div_nonneg dist_nonneg (Real.exp_pos _).le)))
  by_cases hL : D*A ≤ m₀
  · obtain ⟨U,hU,hU'⟩ := h' u m₀ R hL hR l hl
    have hz : Real.exp (-α*m₀) ≤ w := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (he.trans (mul_le_mul_of_nonneg_right hα hm)))
    exact ⟨U,hU,hU'.mono (mul_le_mul_of_nonneg_left
      ((mul_le_mul hz hy hu hw).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hv)))
      (by norm_num))⟩
  have hm' := (lt_of_not_ge hm').le
  obtain ⟨U,hU,hU'⟩ := (h u).2 m₀ R (ht.trans hm') ((le_max_right _ _).trans hm') hR (hn hm')
  have ht' : η*D ≤ 1 := (le_div_iff₀ (by linarith only [hD] : 0 < D)).mp hD'
  have hz : Real.exp (-(motionGap γ K₀ A (m₀/2)/2)) ≤ w := by
    refine Real.exp_le_exp.mpr (neg_le_neg (he.trans ?_))
    rw [motion_gap_eq hg,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact le_min (by linarith only [mul_le_mul_of_nonneg_right hγ hm])
      (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hL) hη.le,
        mul_le_mul_of_nonneg_right ht' s.pos.le,mul_nonneg hK s.pos.le])
  exact ⟨U,hU,hU'.mono (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left (ha 2 le_rfl) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hz hy')) le_rfl) (by norm_num))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildRemotemildFarulJumpiEarlierTrialMotion8Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory

variable {σ : ℝ} (hσ : 0 < σ)
def MildJumpFar (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k : ℕ)
    (H K₀ E δ γ : ℝ) :=
  ∀ {l : ℕ}, l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    ∀ u : ℝ, E*A ≤ u →
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V
        (Real.exp (-δ*u)*d.paperMajor X H k + Real.exp (-(K₀+2)*A)*H)) ∧
      ∀ U : ℝ, u*Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z)
          (2*(Real.exp (-γ*u)*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildWindowiEarlierTrialMotion2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {η : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)

variable {σ : ℝ} (hσ : 0 < σ)
def MildNearWindow (k f : ℕ) (κ η K₀ : ℝ) :=
  ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
  ∀ i ≤ k, obsR ≤ (n₀)^f * rad i →
  ∀ l ∈ Finset.Icc i (k+1), d.MildMotionFull e hσ i l k X H κ η ((↑(2*f:ℕ)):ℝ) K₀

theorem mild_near_window (h : Regime C N θ) (hk : k < endIndex)
    (hl : rad k ≤ obsR) (hN : 2 ≤ N)
    (hu : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ {i k l : ℕ}, i ≤ k → k ≤ endIndex → l ≤ endIndex →
        rad l ≤ obsR → (∀ j < k, rad j ≤ obsR) →
        ∀ {Z : ℝ}, 0 ≤ Z → (∀ j ∈ Finset.Ico i k, obsR / rad j ≤ N^Z) →
          d.MildMotionFull e hσ i k l X H κ η Z K₀) :
    d.MildNearWindow e hσ k f κ η K₀ := by
  intro X H hX i hi hr l hl'
  obtain ⟨hil,hlk⟩ := Finset.mem_Icc.mp hl'
  have ht := hlk.trans hk
  refine hu X hX hil ht hk.le hl (fun j hj => (d.fit.site_le h
    (Nat.le_of_lt_succ (hj.trans_le hlk)) hk.le).trans hl) (by positivity) ?_
  intro j hj
  obtain ⟨hij,hjl⟩ := Finset.mem_Ico.mp hj
  have hjk := hjl.le.trans ht
  have hn : (n₀) ≤ N^2 := (Nat.floor_le s.pos.le).trans
    (d.fit.high.trans (by nlinarith only [hN]))
  rw [Real.rpow_natCast,pow_mul,div_le_iff₀ (d.fit.pos hjk)]
  exact hr.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn f)
    (d.fit.site_le h hij hjk) (d.fit.pos (hi.trans hk.le)).le (by positivity))

theorem mild_near_selected (hk : k < endIndex)
    (h : d.MildNearWindow e hσ k (f+2) κ η K₀)
    (hr : obsR/(n₀)^f ≤ rad i) (hi : i ≤ k)
    (X : TangentV) {H : ℝ} (hX : TrialBudget s w (r₀) X H) :
    ∀ l ∈ Finset.Icc i (k+1), d.MildMotionFull e hσ i l k X H κ η (↑(2*(f+2):ℕ)) K₀ := by
  have hn : 1 ≤ (n₀) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  refine h X hX i hi ?_
  have hu := (div_le_iff₀ (by positivity : 0 < (n₀)^f)).mp hr
  rw [mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega))
    (d.fit.pos (hi.trans hk.le)).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildWindowSumiEarlierTrialMotion3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {K₂ Z y : ℝ}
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
variable {η H u K₀ : ℝ}

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_window_sum {e : s.Shot y} (hk : k < endIndex) {l : ℕ} (hl : k ≤ l) (hl' : l ≤ k+1)
    (h : d.MildNearWindow e hσ k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H)
    (hr : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad (candidate θ (chosenPower Z) k a))
    (p : PT) (hu : 0 ≤ u) (hd : u*Real.exp y ≤ dist p.1 p.2) :
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let L := d.motionAmount X H κ η (↑(2*((largePower θ (chosenPower Z) (2*n))+2):ℕ)) K₀ u k
    ∃ V : (ℕ → Ω) → ℝ, Bound ((ν₀).restrict S) 128 V (((↑(2*(2*n)+1:ℕ)):ℝ)*L) ∧
      ∀ z, ∀ a : Fin (2*(2*n)+1),
        ‖d.shortAnnularEntry hσ e (candidate θ (chosenPower Z) k a) l X p z‖ ≤ V z := by
  intro S L
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  let V (a : I) := d.shortAnnularEntry hσ e (i a) l X p
  have hc (a : I) : Bound ((ν₀).restrict S) 128 (V a) L := by
    have hi : i a ≤ k := candidate_le _
    have ht := d.mild_near_selected e hσ hk h (hr a) hi X hX l
      (Finset.mem_Icc.mpr ⟨hi.trans hl,hl'⟩)
    exact (ht p u hu).1 hd
  have hh := Bound.uniform_sum (T:=fun a z => ‖V a z‖) (by decide)
    Finset.univ (fun a _ => (hc a).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hh
  exact ⟨_,hh,fun z a => Finset.single_le_sum (f:=fun a => ‖V a z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildWindowDiffiEarlierTrialMotion4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {K₂ Z y : ℝ}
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
variable {η H u K₀ : ℝ}
open Shot Alarm.OffBall
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_window_difference {e : s.Shot y} (hk : k < endIndex) {l : ℕ} (hl : k ≤ l) (hl' : l ≤ k+1)
    (h : d.MildNearWindow e hσ k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H)
    (hr : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad (candidate θ (chosenPower Z) k a))
    (p : PT) (hu : 0 ≤ u) {U : ℝ} (hU : u*Real.exp y ≤ U)
    (hw : motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) :
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let L := d.motionAmount X H κ η (↑(2*((largePower θ (chosenPower Z) (2*n))+2):ℕ)) K₀ u k
    let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
    ∃ V : Pairs → ℝ, Bound μ 128 V (((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L)) ∧
      ∀ᵐ z ∂μ, ∀ a : Fin (2*(2*n)+1),
        let T := d.shortAnnularEntry hσ e (candidate θ (chosenPower Z) k a) l X p
        ‖T z.1 - T z.2‖ ≤ V z := by
  intro S L μ
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  let V (a : I) := d.shortAnnularEntry hσ e (i a) l X p
  have hc := (rawInfo W (testing U p.1)).le
  have hS : MeasurableSet S := d.room.self_of_nhds.safe_meas e.bound
  have ht (a : I) : Capped μ 128 (fun z => V a z.1 - V a z.2) (2*L) := by
    have hi : i a ≤ k := candidate_le _
    have hb := d.mild_near_selected e hσ hk h (hr a) hi X hX l
      (Finset.mem_Icc.mpr ⟨hi.trans hl,hl'⟩)
    obtain ⟨Y,hY,hy⟩ := (hb p u hu).2 U hU (fun hm j hj => hw hm j (Finset.mem_Ico.mp hj).2)
    refine (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hS hy.capped).major ?_
    filter_upwards [ae_restrict_of_ae (Twin.same ν₀ hc hY)] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  choose U₀ hU₀ hU' using ht
  have hh := Bound.uniform_sum (T:=fun a z => ‖U₀ a z‖) (by decide)
    Finset.univ (fun a _ => (hU₀ a).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [ae_all_iff.mpr hU'] with z hz a T
  exact ((hz a).trans (le_abs_self (U₀ a z))).trans
    (Finset.single_le_sum (f:=fun a => ‖U₀ a z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

