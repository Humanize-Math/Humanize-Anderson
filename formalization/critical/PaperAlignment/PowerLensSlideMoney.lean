import PaperAlignment.PowerLensSlideSteps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingImmediateAllMoney : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {o : ℕ}

theorem sliding_immediate_all
    (h : d.Register J j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X)
    (hrest : d.Restarts j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X)
    (hk : k ≤ j+1) (hm : Margin A θ D (v+o)) (hh : 0 ≤ H)
    (hσ₀ : (σ₀) ≤ Real.exp (13*A)*(A^6*H))
    (ha : (σ₀)*a₁ ≤ A^g * (A^6*H))
    (hreg : Regime C N θ) (hn : 2 ≤ N) (hr : recentDepth θ ≤ r)
    (hD : r+5 ≤ D) (hjk : j ≤ k) (hφ : 2*φ.radius ≤ A) (hμ : m.d.φ.radius ≤ A)
    (hy : rad j ≤ Real.exp y) (hy' : Real.exp y ≤ rad (j+1))
    (hu : Real.exp y ≤ 1) (ht : y ≤ -β*A) (ht' : A^28*s.startTime ≤ Real.exp y^2)
    (hp : 0 < κ) (hg : 0 ≤ G) (hp' : packing (κ/2) ≤ A) (hg' : G ≤ A)
    (hE : MeasurableSet E) (hw : d.MildMotionGradient e hσ E κ G)
    (hrate : ImmediateRate A (L+14) (overhead θ D + g) (v+o))
    (he : d.SlidingLensMovingRates (immediate_order (overhead θ D + g) (v+o)) (256*((L+14)+4)))
    (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)) (hI : (I.card:ℝ) ≤ A^o)
    (hT : ∀ i ∈ I, d.SlidingGate y (T i)) :
    Bound ((ν₀).restrict (E ∩ (⋃ i ∈ I, T i))) 128 (d.RecentVelocity hσ e k X p)
      ((A^v)⁻¹*(Real.exp (-κ*(dist p.1 p.2/Real.exp y))*H)) := by
  have hA := s.pos
  have hj : j < endIndex := h.last
  refine immediate_union I T hA (by positivity) hI
    (d.immediate_measured e hσ hreg hn hj hjk hk hy X p) ?_
  intro i hi
  obtain ⟨hs,hi'⟩ := he y ht ht' (hT _ hi)
  have hc := d.immediate_response e hσ h hrest hk hm (mul_nonneg (pow_nonneg hA.le 6) hh)
    hσ₀ ha hreg hn hr hD hjk hφ hμ hy hy' hu hp hg hE hw hs
    (fun u => hi' u _ (d.immediate_sensors hj hy)) p
  refine ⟨hs,hc.mono ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hrate hh) (packing_nonneg _)) (by positivity)).trans ?_
  exact (contact_thermal_power hA hp' hg hg' hh (v+o) _).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingImmediatePaidMoney : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {m₀ v₀ o : ℕ} {a : ℝ}

def SlidingRecentPaid (d : Board s w N θ M) (X : TangentV) (H : ℝ) (j : ℕ)
    (e : s.Shot y) (v o : ℕ) (E : Set (ℕ → Ω)) (κ : ℝ) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
    let μ := (ν₀).restrict (E ∩ (⋃ l ∈ I, T l))
    ∀ {k}, j ≤ k → k ≤ j+1 →
    Bound μ 128 (d.RecentVelocity hσ e k X u)
      ((A^v)⁻¹*(Real.exp (-κ*(dist u.1 u.2/Real.exp y))*d.mildFullMajor hσ X H j))

theorem sliding_immediate_paid (uσ : σ ≤ 1/100)
    (hj : j < endIndex) (hreg : Regime C N θ) (hn : 2 ≤ N) (hlog : 100 ≤ Real.log N)
    (hr : recentDepth θ ≤ r) (hD : r+5 ≤ D)
    (hφ : 2*φ.radius ≤ A) (hμ : m.d.φ.radius ≤ A)
    (hy : rad j ≤ Real.exp y) (hy' : Real.exp y ≤ rad (j+1))
    (hu : Real.exp y ≤ 1) (ht : y ≤ -β*A) (ht' : A^(m₀+32)*(r₀) ≤ Real.exp y)
    (hp : 0 < κ) (hg : 0 ≤ G) (hp' : packing (κ/2) ≤ A) (hg' : G ≤ A)
    (hE : MeasurableSet E) (hw : d.MildMotionGradient e hσ E κ G)
    (hrate : ImmediateRate A (L+14) (overhead θ D + (r+13)) (v+o))
    (he : d.SlidingLensMovingRates (immediate_order (overhead θ D + (r+13)) (v+o)) (256*((L+14)+4)))
    (hX : TrialBudget s w (r₀) X (A^6*H)) (hp₀ : d.ShortPointOrders hσ X 128 a)
    (hz : forward (r₀) w.2.1.2.1 X = 0 →
      ∀ {i k}, i ≤ k → k ≤ endIndex → ∀ u, Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X u) 0)
    (hregis : ∀ {H' : ℝ}, 0 ≤ H' →
      ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H' →
      forward (r₀) w.2.1.2.1 X ≠ 0 →
      ind j ∈ between s N θ j →
      (∀ i ≤ j, d.physicalReadings.D i X ≤ A^(j-i)*H') →
      A^m₀ * s.grid.t 0 < s.grid.t (ind j+1) →
      let a₁ := A^(r+13)*H'/(σ₀)
      d.Restarts j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X ∧
      d.Register J j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X ∧ Margin A θ D (v+o)) :
    d.SlidingRecentPaid hσ X H j e v o E κ := by
  intro u ι I T hI hT μ k hjk hk
  have hA := s.pos
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos hA 6)
  have hQ := (d.contact_q_positive hσ hj.le X hh hlog).1
  by_cases hn' : forward (r₀) w.2.1.2.1 X = 0
  · have hh' := d.immediate_zero_cost e hσ hreg hn hj hjk hk hy X u
      (fun hi => hz hn' hi (hk.trans hj) u)
    exact (hh'.mono_measure Measure.restrict_le_self).mono
      (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le hQ))
  obtain ⟨hl,hu'⟩ := d.immediate_start hreg hj hy' ht'
  have hv := d.immediate_velocity hσ hj.le hlog hh hX
  obtain ⟨h₁,h₂,h₃⟩ := hregis (mul_nonneg (pow_nonneg hA.le 6) hQ) hv hn'
    (d.level_inside hreg hj) (d.immediate_past hσ uσ hreg hj.le hp₀ hh) hu'
  refine d.sliding_immediate_all e hσ h₂ h₁ hk h₃ hQ ((balancing_norm hA.le hn').trans hv)
    (g:=r+13) ?_ hreg hn hr hD hjk hφ hμ hy hy' hu ht hl hp hg hp' hg' hE hw
    hrate he u I T hI hT
  have hσ' : (σ₀) ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  exact le_of_eq (by field_simp)


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingImmediatePostMoney : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {D₀ D₁ : Set (ℕ → Ω)} {o : ℕ}

def SlidingCurrentPaid (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (j : ℕ) (e : s.Shot y) (C : ℝ) (v o : ℕ) (D₀ D₁ E : Set (ℕ → Ω)) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
    let μ := (ν₀).restrict ((d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) ∩ (⋃ l ∈ I, T l))
    ∀ {k}, j ≤ k → k ≤ j+1 → ∀ hk : k ≤ endIndex,
      Bound (μ.restrict (d.good ∩ D₀ᶜ ∩ D₁ᶜ)) 128 (d.shortRowEntry hσ hk X e.bound e.arc u)
        (C*((A^v)⁻¹*d.mildFullMajor hσ X H j))

theorem sliding_immediate_post
    (hk : 0 < κ) (hQ : 0 ≤ d.mildFullMajor hσ X H j) (hg : MeasurableSet d.good)
    (h₁ : MeasurableSet D₀) (h₂ : MeasurableSet D₁)
    (hp : d.SlidingBeforeRecent hσ X H j e C v o D₀ D₁ E)
    (hr : d.SlidingRecentPaid hσ X H j e v o ((h₀).safe (obs) ∩ Eᶜ) κ) :
    d.SlidingCurrentPaid hσ X H j e (C+1) v o D₀ D₁ E := by
  intro u ι I T hI hT μ k hjk hk' hk₀
  obtain ⟨V,hV,hV'⟩ := hp u I T hI hT
  have he : Real.exp (-κ*(dist u.1 u.2/Real.exp y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
      (div_nonneg dist_nonneg (Real.exp_pos _).le))
  have hs : MeasurableSet (d.good ∩ D₀ᶜ ∩ D₁ᶜ) := (hg.inter h₁.compl).inter h₂.compl
  have hA := s.pos
  have hW := (hr u I T hI hT hjk hk').norm.mono (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hQ he) (by positivity))
  rw [add_mul,one_mul]
  refine ((hV.add hW (by decide)).mono_measure Measure.restrict_le_self).major
    (d.shortRow_measured hσ hk₀ X e.bound e.arc u).restrict.restrict ?_
  filter_upwards [ae_mono Measure.restrict_le_self hV',ae_restrict_mem (μ:=μ) hs]
    with z hz hz'
  have hx := norm_add_le (d.shortRowEntry hσ hk₀ X e.bound e.arc u z -
    d.RecentVelocity hσ e k X u z) (d.RecentVelocity hσ e k X u z)
  rw [sub_add_cancel] at hx
  exact hx.trans ((add_le_add
    (hz hz'.1.1 hz'.1.2 hz'.2 hjk hk₀) le_rfl).trans (Real.le_norm_self _))


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingImmediateReleaseMoney : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {D₀ D₁ : Set (ℕ → Ω)} {o : ℕ}

def SlidingCurrentSuppressed (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (j : ℕ) (e : s.Shot y) (C : ℝ) (v o : ℕ) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
    ∀ {k}, j ≤ k → k ≤ j+1 → ∀ hk : k ≤ endIndex,
      Bound ν₀ 128 ((⋃ l ∈ I, T l).indicator (d.shortRowEntry hσ hk X e.bound e.arc u))
        (C*((A^v)⁻¹*d.mildFullMajor hσ X H j))

theorem sliding_immediate_release
    (hy : y ≤ -β*A) (hA : 1 ≤ A) (hv : Real.exp (-2*A) ≤ (A^v)⁻¹)
    (hh : 0 ≤ H) (hQ : 0 ≤ d.mildFullMajor hσ X H j)
    (hhQ : H ≤ Real.exp A*d.mildFullMajor hσ X H j)
    (hB : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H))
    (hgood : d.good = (h₀).safe (ind (endIndex)))
    (hs : ∀ l ≤ s.grid.firstFace (-β*A),
      (ν₀).real ((h₀).safe l)ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    (hD : MeasurableSet D₀) (hP : (ν₀).real D₀ ≤ 2*Real.exp (-(256*(historyExponent m+66))*A))
    (hD' : MeasurableSet D₁) (hP' : (ν₀).real D₁ ≤
      3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hE : MeasurableSet E) (hE' : (ν₀).real E ≤
      Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hm : ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (∀ l ∈ I, d.SlidingGate y (T l)) →
            MeasurableSet (⋃ l ∈ I, T l))
    (hcur : d.SlidingCurrentPaid hσ X H j e C v o D₀ D₁ E) :
    d.SlidingCurrentSuppressed hσ X H j e (C+1) v o := by
  have hh₁ := frozenExponent_history m K
  have hh₂ := historyExponent_nonneg m
  have hh₃ : 256*(frozenExponent q m.H K+12) ≤
      (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
  have hx : 256*(historyExponent m+66) ≤ restartPrice m K+2 := by
    unfold restartPrice
    linarith only [hh₁,hh₂]
  have hb : 256*(historyExponent m+66) ≤ 256*(2*(frozenExponent q m.H K)) := by
    linarith only [hh₁,hh₂]
  have hu : 256*(historyExponent m+66) ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
    linarith only [hh₁,hh₂,hh₃]
  have hf : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
  have hface := (s.grid.first_spec
    (((s.grid.logPoint_mono (Nat.zero_le _)).trans e.arc.1).trans hy) hf.le).2.2
  have h₁ := hs (obs) (s.grid.first_le (hy.trans hface))
  have hlast : Real.log (rad (endIndex)) ≤ -β*A := by
    have hl := d.radius_upper le_rfl
    linarith only [hl,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  have h₂ : (ν₀).real d.goodᶜ ≤ Real.exp (-(restartPrice m K+2)*A) := by
    rw [hgood]
    exact hs _ (s.grid.first_le (hlast.trans hface))
  have hmg : MeasurableSet d.good := by
    rw [hgood]
    exact (h₀).safe_meas (s.scheduled d.fit d.small le_rfl).bound
  rw [show -256*(2*(frozenExponent q m.H K*A)) = -(256*(2*frozenExponent q m.H K))*A
    by ring] at hE'
  have hu' := immediate_failure hA hx hb hu h₁ h₂ hE' hP hP'
  intro u ι I T hI hT k hjk hk hk'
  refine immediate_remove s.pos hv hh hQ hhQ (((h₀).safe_meas e.bound).inter hE.compl)
    ((hmg.inter hD.compl).inter hD'.compl) (hm I T hT)
    (order_256 ((hB hk' e.bound e.arc).2 u)) hu' (hcur u I T hI hT hjk hk hk')


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingOpeningLowMoney : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


open Shot Rings

variable {b t o : ℕ}


theorem sliding_opening_low (uσ : σ ≤ 1/100) (a : ShortPulseInitial q hσ)
    (hj : j < endIndex) (hy : y ≤ -β*A) (hA : 2304 ≤ A)
    (ha : 1+|a.C|+q.setup.potential ≤ A)
    (hπ : 200*Real.pi ≤ A)
    (hl : rad j ≤ Real.exp y) (hu : Real.exp y ≤ rad (j+1))
    (hstart : Real.exp y ≤ (⌊A⌋₊:ℝ)^t * (r₀))
    (hS : Real.exp y^2 ≤ A^(t*2+4)*s.startTime)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hjet : ∀ {k} (hk : k ≤ j+1),
      Capped ((ν₀).restrict ((h₀).safe (obs))) 256 (d.supplied X (hk.trans hj) (obs))
      (2*A^b*(A^6*H)/s.startTime))
    (hB : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H))
    (hs : (ν₀).real ((h₀).safe (obs))ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    (hQ : 0 ≤ d.mildFullMajor hσ X H j) (hhQ : H ≤ Real.exp A*d.mildFullMajor hσ X H j)
    (hv : Real.exp (-2*A) ≤ (A^v)⁻¹)
    (hmask : d.SlidingLensSmallRates (low_order (openingPower (t*2+4) b+t) (v+o)) 512)
    (hcost : Real.exp (-A) ≤ (A^(openingPower (t*2+4) b+t+(v+o)))⁻¹/2) :
    d.SlidingCurrentSuppressed hσ X H j e (1+1) v o := by
  have ha₁ := s.pos
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos ha₁ 6)
  have he := ((Real.le_log_iff_exp_le (d.fit.pos hj)).mpr hu).trans (d.radius_upper hj)
  have hsmall : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [he,ha₁]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    linarith only [hπ,he,Real.add_one_le_exp (-y)]
  have hs₀ := (d.earlier_start_major hj hl hstart hh X).trans
    (mul_le_mul_of_nonneg_left (d.mild_face_full_major hσ X uσ H hj.le
      (fun hi => d.contact_peak_finite hσ hB hi)) (pow_nonneg ha₁.le t))
  have hs' : (ν₀).real (((h₀).safe (obs)) ∩ univ)ᶜ ≤
      Real.exp (-(256*(historyExponent m+65))*A) := by
    rw [Set.inter_univ]
    refine hs.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) ha₁.le))
    unfold restartPrice
    linarith only [historyExponent_nonneg m,frozenExponent_history m K]
  intro u ι I T hI hT k _ hk hk'
  have hm := fun l hl => hmask y hy (hT l hl)
  have hU : MeasurableSet (⋃ l ∈ I, T l) := MeasurableSet.biUnion I.countable_toSet (fun l h => (hm l h).1)
  have hx := (d.opening_entry e hσ a hk' hA ha hsmall hS hX (hjet hk) u)
  have hx' := hx.mono (mul_le_mul_of_nonneg_left hs₀ (by positivity))
  rw [←mul_assoc,←pow_add] at hx'
  refine immediate_remove ha₁ hv hh hQ hhQ ((h₀).safe_meas e.bound) MeasurableSet.univ hU
    (order_256 ((hB hk' e.bound e.arc).2 u)) hs' ?_
  rw [Measure.restrict_univ,one_mul,inter_comm,←Measure.restrict_restrict hU]
  refine opening_events I T ha₁ hQ hI hx' ?_
  intro l hl
  obtain ⟨hle,hu'⟩ := hm l hl
  exact ⟨hle,opening_mass (by linarith only [hA]) hle
    (hu' 0 0 (by positivity)) hcost⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end

