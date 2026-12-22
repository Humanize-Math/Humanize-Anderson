import Critical.AnnulusPowerSequence

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highEndFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace Bounds16
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cum16 A B C (T₀) R L k
local notation "W₀" => Real.exp t


theorem finish16 {hG : matrixCube G (1/8)} {v : UV}
    (h : Bounds16 o (reads hG v t) U E p t n k A B C R L δ)
    (hK : 0 ≤ K) (hp : Prices16 o t n k p J K)
    (hs : (D₀)*(δ^16+K) + 65536*J^16*C*(T₀) ≤ ε^8)
    (hε : 0 ≤ ε) (he : ε ≤ start16) (hr : 12*(Real.exp t)^2 ≤ ε) :
    mass16 (reads hG v t n) ≤
      6 * initial16 (D₀) (W₀) * Real.exp ((2*10^64)*n*ε) := by
  have hd := h.scale_nn
  have ht := (volumeFee_pos o.ξ o.hi).le
  have hc := h.smooth
  have hu : (D₀)*δ^16 ≤ 1/2 := calc
    _ ≤ (D₀)*(δ^16+K) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK) hd
    _ ≤ _ := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := hs
    _ ≤ start16^8 := pow_le_pow_left₀ hε he _
    _ ≤ _ := by unfold start16; norm_num
  have hi : 0 ≤ initial16 (D₀) (W₀) := by
    have := start16_pos
    unfold initial16
    positivity
  by_cases hn : n ≤ k+2
  · have hh := h.early_mass hn le_rfl hu
    rw [← initial16_eq] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right ?_ hi).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))
    unfold start16
    norm_num
  have hn' : k+1+1 ≤ n := by omega
  have hh := h.early_mass (by omega) hn' hu
  rw [← initial16_eq] at hh
  have hg := shifted_balance16 (k:=k+1) (n:=n-(k+1)) hG v hε he hr hi hh
    (fun i hin => h.propagation hK hp hs (by omega : k+1+i < n))
  rw [Nat.add_sub_of_le (by omega : k+1 ≤ n)] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  gcongr
  omega

end Bounds16

end Critical.Shield.Spatial.Quartic
