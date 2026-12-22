import PaperAlignment.ShapeJumpPulses
import PaperAlignment.ShapeJumpPrefix
import PaperAlignment.ShapeMovedPulse
import Critical.TangentSlotPulseRotate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpCollectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpCollectSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpCollectBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}
theorem shapeCollectPrice (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (x X : TangentV) (hj : j < endIndex) {e₀ : ℕ}
    (ha : seedPulseFactor q B ≤ A) (he : i < level (F₀.pinned rₛ) N θ (j+1)) (hi : i < (F₀.pinned rₛ).grid.k)
    (S : Set (ℕ → Ω)) (hS : MeasurableSet S) (hSi : S ⊆ (h₀).safe i)
    (hh : d.shapeStopCharges (C:=C) c o) (p : PT)
    (hz : o < j → ∀ z ∈ S, ∃ k : ℕ, ∃ hk : k ≤ j,
      StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k ∧
      d.absent (hk.trans hj.le) i ((F₀.pinned rₛ).grid.logPoint (i+1)) p z) :
    let a := (h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
    let e := h.geometry d.fit hg hq
    let d₀ := e.budget h.ready
    let H := d.shapeRequest d₀ e.size x X j
    let hπ := (pause_le (F₀.pinned rₛ) N θ (j+1) i).trans hj
    let V := totalMotion d hπ X i
    let U := strip χ A * H / ((F₀.pinned rₛ).grid.t (i+1))^3
    0 ≤ H → Move.Full d X 128 H c →
    (j ≤ o → ‖Trajectory.Body.kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ A^e₀*H ∧
      Capped ((ν₀).restrict S) 128 (pulseChange a 0 V p) U) →
    (o < j → ∀ k, ∀ hk : k ≤ j, StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k →
      let h' := hk.trans hj.le
      Capped ((ν₀).restrict (S ∩ {z | d.absent h' i ((F₀.pinned rₛ).grid.logPoint (i+1)) p z}))
        128 (pulseChange a (Move.force d h' h' X) V p) U) →
    Capped ((ν₀).restrict S) 128 (d.shapePulseRead hπ X hi p)
      (((j:ℝ)+1)*(A^(oldPower (o+e₀))*H+strip χ A*H)) := by
  intro a e d₀ H hπ V U hH hs hb hu

  have ht := (F₀.pinned rₛ).grid.pos (i+1)
  have hκ : 0 ≤ strip χ A := (Real.exp_pos (offsetGain χ/2*A)).le
  have hQ := add_nonneg (mul_nonneg (pow_nonneg (F₀.pinned rₛ).pos.le (oldPower (o+e₀))) hH) (mul_nonneg hκ hH)

  have hT : a.S = (F₀.pinned rₛ).grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(F₀.pinned rₛ).grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]

  rcases le_or_gt j o with hjo|hoj
  · have hm : Capped ((ν₀).restrict S) 128 (seedWarm N A θ w X a p)
        (A^(oldPower (o+e₀))*H/((F₀.pinned rₛ).grid.t (i+1))^3) := by
      have hh' := div_nonneg (mul_nonneg (pow_nonneg (F₀.pinned rₛ).pos.le (oldPower (o+e₀))) hH) (pow_nonneg ht.le 3)
      refine ⟨_,(Bound.constant (μ:=ν₀) (Real.norm_of_nonneg hh').le).mono_measure
        Measure.restrict_le_self,?_⟩
      exact .of_forall fun z => d.shapePulseSeedLimit h hg hq x X hj he hjo ha hi p z (hb hjo).1
    refine Capped.mono (paid_response ht hm (hb hjo).2 ?_) (le_mul_of_one_le_left hQ ?_)
    · intro z
      rw [← hT]
      exact d.shapePulseOrigin hπ X hi p z
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)

  let F (k : Fin (j+1)) := {z | d.absent (k.isLt.trans_le hj).le i
    ((F₀.pinned rₛ).grid.logPoint (i+1)) p z}
  let Q (k : Fin (j+1)) := StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k.val
  refine joined_over hS F Q (fun k => d.absent_meas (k.isLt.trans_le hj).le i ((F₀.pinned rₛ).grid.logPoint (i+1)) p) hQ ?_ ?_
  · intro k hk
    have hc : k.val ≤ j := Nat.le_of_lt_succ k.isLt
    have hF : MeasurableSet (F k) := d.absent_meas (k.isLt.trans_le hj).le i ((F₀.pinned rₛ).grid.logPoint (i+1)) p

    have hm := hh h hg hq x X hj hs hi he hc hk p
      (μ:=(ν₀).restrict (S ∩ F k))
      (Measure.restrict_mono (inter_subset_left.trans hSi) le_rfl)
      ((ae_restrict_mem (hS.inter hF)).mono (fun z hz => hz.2))

    have hall : A^(oldPower o)*H/((F₀.pinned rₛ).grid.t (i+1))^3 ≤ A^(oldPower (o+e₀))*H/((F₀.pinned rₛ).grid.t (i+1))^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (d.fit.positive.le.trans d.fit.low) (by unfold oldPower; omega)) hH) (pow_nonneg ht.le _)
    refine paid_response ht (hm.mono hall) (hu hoj k.val hc hk) ?_
    intro z
    rw [← hT]
    exact d.shapePulseRestart hπ X hi (hc.trans hj.le) p z
  · intro z hzs
    obtain ⟨k,hk,hv,hw⟩ := hz hoj z hzs
    exact ⟨⟨k,Nat.lt_succ_of_le hk⟩,hv,hw⟩

theorem shapePulseShift (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (l : ℕ)
    (a : Contact (ℕ → Ω) β) (p : PT) :
    pulseChange a (Move.force d hi hi X) (totalMotion d hk X l) p =
      fun z => pulseChange a (Move.force d hi hi X) (totalMotion d hi X l) p z -
      pulseChange a 0 (Move.changeResponse d X hi hk l) p z := by
  funext z
  have he : totalMotion d hk X l z - Move.force d hi hi X z =
      totalMotion d hi X l z - Move.force d hi hi X z - Move.changeResponse d X hi hk l z := by
    rw [Move.changed]
    unfold totalMotion
    abel
  simp only [pulseChange,he,ContinuousLinearMap.sub_apply,inner_sub_right,
    Pi.zero_apply,sub_zero]

/-- Exchanges of the initial strip with an earlier one only involve
the noise directions added between the two stopping indices. -/
def shapePulseShifts (hj : j < endIndex) (X : TangentV) (l f n o : ℕ) (H χ : ℝ)
    (E : Set (ℕ → Ω)) :=
  o < j → ∀ i, i < l → ∀ hi : i < (F₀.pinned rₛ).grid.k, A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1) →
    (F₀.pinned rₛ).grid.t (l+1) ≤ A^(f+2+2*(4*n))*(F₀.pinned rₛ).grid.t (i+1) →
    ∀ k, ∀ hk : k ≤ j, StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k →
    ∀ p : PT,
    let a := (h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
    let hπ := (pause_le (F₀.pinned rₛ) N θ (j+1) i).trans hj
    let V := Move.changeResponse d X (hk.trans hj.le) hπ i
    Capped ((ν₀).restrict (d.shapeSlotSafe (j+1) E)) 128 (pulseChange a 0 V p)
      (strip χ A * H / 2 / ((F₀.pinned rₛ).grid.t (i+1))^3)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shapePulseEnvelope (h : 2 ≤ A) (hj : (j:ℝ)+1 ≤ A)
    (hH : 0 ≤ H) (hχ : A^(oldPower o) ≤ strip χ A) (r : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    σ⁻¹*(((j:ℝ)+1)*(A^(oldPower o)*H+strip χ A*H)) ≤
      strip χ A*(A^(r+13)*H/σ) := by
  have ha : 1 ≤ A := by linarith only [h]
  have hc : 1 ≤ strip χ A := (one_le_pow₀ ha).trans hχ
  have hp := zero_le_one.trans hc
  have he : 2*A ≤ A^(r+13) :=
    (show 2*A ≤ A^2 by nlinarith only [h]).trans (pow_le_pow_right₀ ha (by omega))
  calc
    _ ≤ σ⁻¹*(A*(strip χ A*H+strip χ A*H)) := by
      have ha' := zero_le_one.trans ha
      gcongr
    _ = strip χ A*((2*A)*H/σ) := by ring
    _ ≤ _ := by gcongr


end Board
end Gauge
end Critical.Shield.Method.Vary
end
