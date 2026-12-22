import Critical.TransitArcMotionWindow
import Critical.TransitArcMeanSignal
import Critical.TransitArcMeanExpense

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 470000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanTransferSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}

open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}

variable {u : Coordinates.Kinetic} {hr' : 0 < t/512}

variable {c H : ℝ} {i : UnitTorus}

variable {U V : (ℕ → Ω) → Op} {X : Op} {F₀ : ℝ}



variable {L₀ : ℝ}



open Modes

theorem SignalWindow.compare (e : SignalWindow δ B α ξ ρ N)
    (ht : 0 < t) (hu : t ≤ 1) (hπ : 2*Real.pi*Real.sqrt t ≤ 1)
    {G₀ : KineticMatrix} (hG : matrixCube G₀ (1/8))
    (hD : d.ref.D = (matrixKinetic G₀ hG).D) (hV : ∀ z, Decay.Prepared (d.V z) (Real.sqrt t) B)
    (g : Secure d t a (t/δ)) (hu' : ‖u‖ ≤ 1/32) (ha : ‖a‖ ≤ 1/32)
    (he : ‖u-a‖ ≤ (N^4)⁻¹) (hs : StronglyMeasurable (reaction d t a))
    (hq : StronglyMeasurable Q) (hi : Integrable Q μ₀) (hj : Integrable U μ₀)
    (hmove : U = moved d t u Q a)
    (hσ : 0 ≤ σ) (v : BaseMotion W hr' Q (Real.sqrt t) (t^2*σ) N ξ C α) (l m : Fin 4) :
    |cosine (mean μ₀ (signal t a U)) l m - cosine (mean μ₀ (signal t u Q)) l m| ≤
      N^(-(2*ρ))*σ/4 := by
  obtain ⟨D,β,γ,K,hb,hg,hn,hα,hα',hK,hf,hpay⟩ := e
  have hw := Real.sqrt_pos.mpr ht
  have hw' := Real.sqrt_le_one.mpr hu
  have hp : 0 < N := by linarith only [hn]
  have hk : 0 < 64*α := by positivity
  have h₀ := hg.pos
  have hh (z) := hb.sample hw hw' hπ (Real.sq_sqrt ht.le) hG z hr' hD
    (fun {_ _} hf => hV z hf) g
  obtain ⟨b⟩ := Seed.cover hw
  have hj' : StronglyMeasurable U := by
    rw [hmove,moved_switched_pair]
    exact ((stronglyMeasurable_const.add (hs.mul stronglyMeasurable_const)).mul hq).mul
      (stronglyMeasurable_const.add (stronglyMeasurable_const.mul hs))
  have h₁ := mean_rows (P:=P) b hw hk (by positivity : 0 ≤ t*(t*σ*N)) hq
    (hr:=hr') (by
      intro p q
      refine (v.far p q).mono ?_
      unfold Shield.Alarm.OffBall.Source.edge
      rw [show 128*α = 2*(64*α) by ring]
      exact le_of_eq (by ring))
  have h₂ := mean_rows (P:=P) b hw hk (by positivity : 0 ≤ t*(t*σ*K/N)) (hj'.sub hq)
    (hr:=hr') (by
      intro p q
      have ha' : 0 ≤ t^2*σ := by positivity
      have hz := v.across_far hw ha' hp.le hα hα' p q
      have hr₀ := hg.pass hw hw' hπ (Real.sq_sqrt ht.le) hn hr' hu' ha he hs hq hh
        (by unfold blockScale Shield.Alarm.OffBall.Source.edge; positivity) hz
      rw [hmove,moved_switched_pair]
      refine Bound.mono hr₀ ?_
      unfold Shield.Alarm.OffBall.Source.edge
      rw [show 128*α = 2*(64*α) by ring]
      have hb₀ : 0 < blockScale (Real.sqrt t) := by unfold blockScale; positivity
      exact le_of_eq (by field_simp; ring))
  obtain ⟨X,hx,hx',h₃⟩ := h₁.cost ht hu hr' hk (by positivity) (by positivity) hK hf l m
  obtain ⟨Y,hy,hy',h₄⟩ := h₂.cost ht hu hr' hk (by positivity) (by positivity) hK hf l m
  refine (signal_difference ht hu (hu'.trans (by norm_num)) (ha.trans (by norm_num))
    hi hj hx hy h₃ h₄).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hx' (by positivity))
    (mul_le_mul_of_nonneg_left hy' (by positivity))).trans (hpay ht hσ (norm_nonneg _) he)

end Critical.LinearFlow.Meter
