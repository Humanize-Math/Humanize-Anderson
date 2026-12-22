import PaperAlignment.EarlierUniFirst
/-! Initial rows under the physical two-sample resampling, with a single exceptional set for all gates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierUniProbesUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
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



variable {V : Input} {γ η T δ α ζ₁ K' K₁ : ℝ} {e}


variable {r U t : ℝ}

theorem uni_decay_floor (hr : 0 < r) (hR : 0 ≤ R) (hu : R ≤ U) (hT : 0 ≤ T)
    (hγ : δ ≤ γ) (hη : δ ≤ η) (hα : δ ≤ α/4) (hd : 0 < δ)
    (hξ : 22 ≤ ξ) (hA : 0 ≤ A) (ht : Real.exp (-(6*A)) ≤ t) :
    let E := (T+1)*earlierDecayFloor δ ((ξ-21)*A) (R/r)
    let c := earlierRateScale α ξ A (U/4/r)
    T*Real.exp (-(η*(U/r))) ≤ E ∧ Real.exp (-(γ*(R/r))) ≤ E ∧
      1/c ≤ E ∧ Real.exp (-ξ*A) ≤ t*E := by
  intro E c
  have he : earlierDecayFloor δ ((ξ-21)*A) (R/r) ≤ E :=
    le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left hT)
  have h₀' := div_nonneg hR hr.le
  have h₁ := div_le_div_of_nonneg_right hu hr.le
  have hh : Real.exp (-((ξ-21)*A)) ≤ earlierDecayFloor δ ((ξ-21)*A) (R/r) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  refine ⟨mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity : 0 ≤ T+1),
    le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) he,le_trans ?_ he,?_⟩
  · exact (min_le_left _ _).trans (mul_le_mul hη h₁ h₀' (hd.trans_le hη).le)
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hγ h₀')
  · rw [one_div]
    unfold c earlierRateScale earlierDecayFloor
    rw [←Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
    refine le_min ?_ (min_le_right _ _)
    rw [show α*(U/4/r) = α/4*(U/r) by ring]
    exact (min_le_left _ _).trans (mul_le_mul hα h₁ h₀' (hd.trans_le hα).le)
  refine le_trans ?_ (mul_le_mul ht (hh.trans he) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ht))
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [hA]

variable (d) in
def UniFirstTwins {σ : ℝ} (hσ : 0 < σ) (e : s.Shot y) (D E : Set (ℕ → Ω)) (x : UnitTorus) (p : ℕ)
    (U R δ S : ℝ) :=
  ∃ Y : ((ℕ → Ω) × (ℕ → Ω)) → ℝ, Bound (twins W (testing U x)) p Y S ∧
  ∀ V : Input, ∀ᵐ b ∂twins W (testing U x), b.1 ∉ D → b.2 ∉ D → b.1 ∉ E → b.2 ∉ E →
    b.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    b.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ a : PT, dist x a.1 ≤ R/240 → dist x a.2 ≤ R/240 →
      ‖d.lensFirstEntry e hσ V a b.2-d.lensFirstEntry e hσ V a b.1‖ ≤
        Y b * shortSize s V * earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/Real.exp y)

variable {D' E' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}

theorem uni_first_twins {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (hn : 0 < p)
    (ht : Bound ν₀ p (h₀).width (A^5/s.startTime))
    (hw : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hδ : 0 < δ) (hδ' : δ ≤ lensDecay q hσ uσ/10) (hγ : δ ≤ γ)
    (hp : RateProbes s K₁) (hj : (1+allGain m K₁)^(s.grid.firstFace y) ≤ A^l)
    (hK : 0 ≤ K') (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hR : Real.exp y ≤ R) (hU : 1200^(2*n)*R ≤ U₀) (hA : 1200^(2*n)*R ≤ A^3*Real.exp y)
    (hη : δ ≤ η) (hα : δ ≤ α/4) (hζ : δ ≤ ζ₁) (hT : 0 ≤ T)
    (h₁ : Real.exp (-(6*A)) ≤ s.startTime)
    (h₂ : s.grid.firstFace y < s.grid.k)
    (h₃ : U₀/5+2*m.padding φ (h₀).data.i s.grid (s.grid.firstFace y) ≤ U₀)
    (h : d.BareObservation e D' n Y₀)
    (g : d.UniWindow e E' D G L α K F) (hD : D*Real.exp y ≤ U₀)
    (hp' : ∀ᵐ b ∂twins W (testing U₀ x),
      (h₀).ProbeWindow (obs) x b.1 b.2 U₀ K' C η (T*Real.exp (-(ζ₁*(U₀/obsR)))))
    (hr : ∀ V : Input, ∀ᵐ b ∂twins W (testing U₀ x),
      b.1 ∈ (h₀).safe (obs) → b.2 ∈ (h₀).safe (obs) →
      d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) b.1 b.2) :
    d.UniFirstTwins hσ e D' E' x p U₀ R δ
      (uniFirstTariff q hσ uσ A J (earlierJetPrice q (2*n) K' C G L*(T+1)) i l) := by
  let ξ₀ := Room.focusedExponent m
  have hξ : 22 ≤ ξ₀ := by unfold ξ₀ Room.focusedExponent;linarith only [historyExponent_nonneg m]
  have hR' := (Real.exp_pos _).trans_le hR
  have hu : R ≤ U₀ := (le_mul_of_one_le_left hR'.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1200))).trans hU
  have hm := q.setup.nonneg
  have h₄ := earlier_jet_coeff_nn q hK hC
  have h₅ : 0 ≤ earlierJetPrice q (2*n) K' C G L*(T+1) := by
    unfold earlierJetPrice earlierMultiplier; positivity
  obtain ⟨Y,hY,hy⟩ := d.uni_first_moment e hσ uσ ((ξ₀-21)*A) hn ht hw hS hJ hδ' hγ hp hj h₅ x R U₀
  refine ⟨Y,hY,?_⟩
  intro V
  obtain ⟨h₆,h₇,h₈,h₉⟩ := uni_decay_floor (Real.exp_pos y) hR'.le hu hT hη hζ hα hδ hξ s.pos.le h₁
  filter_upwards [g x hD, hp', hr V, (h₀).twin_bare_jet d.room V h₂ x h₃]
    with b hb hp₁ hr₁ ht₁ h₁' h₂' h₃' h₄' hz hz'
  have hg : d.RateGates e x b.1 b.2 U₀ K F G L (earlierRateScale α ξ₀ A (U₀/4/obsR)) ξ₀ :=
    hb h₃' h₄' hz hz'
  refine hy b V (hr₁ hz hz') ?_
  exact (earlier_initial_finite hp₁ hg (hδ.le.trans hη) hK hC hG hL hR hU hA
    h₆ h₇ h₈ h₉ (ht₁ hz hz') h h₁' h₂' hw hp hj).trans_eq (by ring)


end Board
end Gauge
end Critical.Shield.Method.Vary
end