import Critical.AnnulusBallExterior
import Critical.AlarmMassBaseWindow
import Critical.JointScanBoot

/-! Events on the original sequence of white noises. Their local
sigma-algebra includes all L² tests supported in the physical ball,
for every noise coordinate, including the original one. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance inputSelectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (supply P) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {L B : ℝ} {E : Set (ℕ → Ω)}

def BallInput (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (E : Set (ℕ → Ω)) (R : ℝ) : Prop :=
  ∃ y : UnitTorus, MeasurableSet[(rawInfo W (Metric.closedBall y R)).space] E

theorem BallInput.measurable {R : ℝ} (h : BallInput W E R) : MeasurableSet E := by
  obtain ⟨y,hy⟩ := h
  exact (rawInfo W _).le _ hy

def inputRadius (φ : UnitTorusMollifier) (m : Method q.setup) (L B κ ε r : ℝ) :=
  |κ| + m.separation φ L B * (ε/r)

theorem inputRadius_limit (φ : UnitTorusMollifier) (m : Method q.setup)
    (L B : ℝ) {ε r t : ℕ → ℝ} (he : Tendsto (fun n => ε n / r n) atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => inputRadius φ m L B (t n) (ε n) (r n)) atTop (𝓝 0) := by
  simpa only [inputRadius,abs_zero,mul_zero,add_zero] using
    ht.abs.add (he.const_mul (m.separation φ L B))

theorem inputRadius_bound (ho : v.p.Origin W φ L B) (κ : ℝ) :
    let a := inputRadius φ m L B κ v.p.i.ε v.radius
    0 < a ∧ m.padding φ v.p.i v.p.r 0 ≤ a * v.radius ∧ κ*v.radius ≤ a*v.radius := by
  intro a
  obtain ⟨c,hc⟩ := ho.born
  have hs := m.separation_pos φ L B
  have he := v.p.i.positive
  have hr := v.radius_pos
  have hp := hc.padding (lt_of_le_of_lt (Nat.zero_le _) v.inside)
    (le_refl (8*m.separation φ L B))
  have hw : Real.sqrt v.p.τ ≤ v.p.i.ε := by
    rw [← Source.Boot.start_sq v,Real.sqrt_sq (Real.exp_pos _).le]
    exact (Source.Boot.start_small hc).1
  unfold a inputRadius
  refine ⟨by positivity,?_,mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) hr.le⟩
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hr.ne']
  linarith only [hp,mul_le_mul_of_nonneg_left hw hs.le,mul_nonneg (abs_nonneg κ) hr.le]

structure InputMap (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (supply P) scope) where
  read : Space Ω → ℕ → Ω
  preserved : MeasurePreserving read (supply P) (Seed.product P : Measure (ℕ → Ω))
  good : ∀ᵐ z ∂supply P, ∀ k ≤ v.j,
    m.data W φ v.p.i v.p.r k (restore W (read z)) = m.data W φ v.p.i v.p.r k z

theorem input_map [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (supply P) scope) : Nonempty (InputMap W φ v) := by
  obtain ⟨F,hF,h⟩ := m.source_rebuild W φ v.p.i v.p.r v.j
  exact ⟨⟨F,hF,h⟩⟩

namespace InputMap

def realized (a : InputMap W φ v) (E : Set (ℕ → Ω)) : Set (Space Ω) :=
  {z | a.read z ∈ E ∧ ∀ k ≤ v.j,
      m.data W φ v.p.i v.p.r k (restore W (a.read z)) = m.data W φ v.p.i v.p.r k z}

theorem prob (a : InputMap W φ v) (hE : MeasurableSet E) :
    (supply P).real (realized a E) = (Seed.product P : Measure (ℕ → Ω)).real E := by
  have h : realized a E =ᵐ[supply P] a.read ⁻¹' E := by
    filter_upwards [a.good] with z hz
    exact propext ⟨fun h => h.1,fun h => ⟨h,hz⟩⟩
  exact (measureReal_congr h).trans (a.preserved.measureReal_preimage hE.nullMeasurableSet)

theorem shield (a : InputMap W φ v) (ho : v.p.Origin W φ L B) (h : BallInput W E (κ*v.radius)) :
    Shielded W φ v (a.read ⁻¹' E) (inputRadius φ m L B κ v.p.i.ε v.radius) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := inputRadius_bound (W := W) (φ := φ) (v := v) ho κ
  exact (raw_separate W φ v y h₁ h₂ h₃).transfer hy a.preserved a.good

end InputMap
end Critical.Shield.Alarm.OffBall
