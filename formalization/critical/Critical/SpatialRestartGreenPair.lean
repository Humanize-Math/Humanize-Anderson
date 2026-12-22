import Critical.SpatialRestartGreenFilter

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

def amplitude (ht : 0 < τ) (T : Op) (p : PT) (r κ : ℝ) :=
  Real.sqrt (Shot.Thermal.energy ht T (Decay.radial p.1 r κ) (Decay.radial p.2 r κ))

theorem pair {ht : 0 < τ} (T : Op) (p : PT)
    {f g : UV} (hf : LocalLeg ht f p.1 r κ C) (hg : LocalLeg ht g p.2 r κ D) :
    ‖⟪f,T g⟫_ℂ‖ ≤ C*D*amplitude ht T p r κ := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  have hh := weighted_pair ht T (Decay.radial p.1 r κ) (Decay.radial p.2 r κ)
    (Decay.weight (screeningDistanceWeight p.1 r κ) u) (Decay.weight (screeningDistanceWeight p.2 r κ) v)
  dsimp only at hh
  rw [Decay.radial,Decay.radial,weight_cancel,weight_cancel] at hh
  unfold amplitude Decay.radial
  exact hh.trans ((mul_le_mul hu (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hu)).trans_eq (by ring))

private theorem cross (T : Op) {f g : UV} (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ D) :
    ‖⟪f,T g⟫_ℂ‖ ≤ C*(‖T‖*D) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hf
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hf))

theorem change_pair {ht : 0 < τ} (T : Op) (p : PT)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 ≤ κ) {E : ℝ} (hE : E ≤ 1)
    {f g u v e e' : UV}
    (hf : LocalLeg ht f p.1 r κ L) (hg : LocalLeg ht g p.2 r κ L)
    (huv : LocalLeg ht u p.1 r κ L)
    (h₁ : LocalLeg ht (f-u) p.1 r κ (D*L))
    (h₂ : LocalLeg ht (g-v) p.2 r κ (D*L))
    (he : ‖e‖ ≤ L*E) (he' : ‖e'‖ ≤ L*E) :
    ‖⟪f-e,T (g-e')⟫_ℂ - ⟪u,T v⟫_ℂ‖ ≤
      L^2*(2*D*amplitude ht T p r κ + 3*E*‖T‖) := by
  have hb : ‖g-e'‖ ≤ 2*L := by
    have hg' := hg.bound hr hu hk
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hg' (he'.trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans hg') hE)))
  have heq : ⟪f-e,T (g-e')⟫_ℂ - ⟪u,T v⟫_ℂ =
      (⟪f-u,T g⟫_ℂ + ⟪u,T (g-v)⟫_ℂ) - (⟪f,T e'⟫_ℂ + ⟪e,T (g-e')⟫_ℂ) := by
    simp only [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (pair T p h₁ hg) (pair T p huv h₂)))
    ((norm_add_le _ _).trans (add_le_add (cross T (hf.bound hr hu hk) he') (cross T he hb)))).trans_eq ?_)
  ring

end Critical.Shield.Method.Vary.Gauge.Board.Green
