import Critical.ScoreBank
import Critical.LocalUpperDistance

/-! A common spatial weight bound for all the finite probe families.
The normalization is controlled before taking signed permutations. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

variable {D : ℝ} (hb : 0 ≤ D) (d : Direct.List) (n : ℕ)

def method (m : Method q.setup) : Method q.setup :=
  { m with probes := (bank hb d n).tests }

def family (m : Method q.setup) : Family (method hb d n m) :=
  ⟨n+1,table hb d n,inferInstance,Or.inr rfl⟩

private theorem base_norm (v : Pulse) (s : Pulse.Axes) :
    ‖(v.permute s).plane 0‖ = ‖v.plane 0‖ := by
  apply tendsto_nhds_unique_of_eventuallyEq (v.permute s).euclidean_zero.norm v.euclidean_zero.norm
  exact .of_forall fun t => v.permute_euclidean_norm s t

theorem cooled (i : Fin (bank hb d n).m) :
    let v := (bank hb d n).list i
    ‖v.plane 0‖/2 ≤ ‖v.euclidean v.γ‖ := by
  let z := (Fintype.equivFin (Fin (n+1) × Pulse.Axes)).symm i
  let v := table hb d n z.1
  change ‖(v.permute z.2).plane 0‖/2 ≤ ‖(v.permute z.2).euclidean v.γ‖
  rw [base_norm, v.permute_euclidean_norm]
  exact cooler (profile hb (d.probe (Nat.unpair z.1).1)) (Nat.unpair z.1).2

def ceiling (D : ℝ) :=
  16*Real.exp (2*(2*Real.pi)^2)*Real.exp (1+2*Real.pi*(D+3))

theorem bounded (i : Fin (bank hb d n).m) :
    let v := (bank hb d n).list i
    (‖v.euclidean v.γ‖/2)⁻¹*v.tailConst 1 ≤ ceiling D := by
  let v := (bank hb d n).list i
  obtain ⟨hd,hγ⟩ : v.δ = D+3 ∧ v.γ ≤ 1 := radius_time hb d n i
  have hc : ‖v.plane 0‖ ≤ 2*‖v.euclidean v.γ‖ := by
    have hh : ‖v.plane 0‖/2 ≤ ‖v.euclidean v.γ‖ := cooled hb d n i
    linarith only [hh]
  change (‖v.euclidean v.γ‖/2)⁻¹*v.tailConst 1 ≤ ceiling D
  rw [inv_mul_le_iff₀ (half_pos (v.euclidean_pos v.time.le)),Pulse.tailConst,hd]
  simp only [one_mul,mul_one]
  have h : Real.exp (2*v.γ*(2*Real.pi)^2) ≤ Real.exp (2*(2*Real.pi)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hγ]) (sq_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos (1+2*Real.pi*(D+3))).le)
    (by positivity) (by positivity)).trans_eq ?_
  unfold ceiling
  ring

theorem common (m : Method q.setup) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, (method hb d n m).Localized w 1 (ceiling D) := by
  have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ i : Fin (bank hb d n).m, ∀ y : UnitTorus,
      let v := (bank hb d n).list i
      ‖Decay.weight (screeningDistanceWeight y w 1) (v.probe w y)‖ ≤
        (‖v.euclidean v.γ‖/2)⁻¹*v.tailConst 1 :=
    eventually_all.mpr fun i => ((bank hb d n).list i).weighted_probe zero_lt_one
  filter_upwards [hh] with w hw y i
  exact (hw i y).trans (bounded hb d n i)

end Critical.Shield.Alarm.Selection

