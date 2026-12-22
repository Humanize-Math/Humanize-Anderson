import Critical.JointHighData

/-! Joint stationarity and tensor linearity for the physical statistics
taken at the earlier time. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Alarm.Mass.Force
open scoped ContinuousMap

def centered (P : ProbabilityMeasure Ω) (b : Look Ω m) (F G : UnitTorusL2) :=
  centeredKernelStatistic (supply P) (fun z => (⟪F,b.field z G⟫_ℂ).re)

def vector (b : Look Ω m) (n : ℕ) (f : Endpoint) : UnitTorusL2 :=
  torusFourierHeat _ (peeling b.fine).le
    (unitCoarseTestL2 (f.window (Real.exp_pos b.x) n))

def atOrigin (P : ProbabilityMeasure Ω) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint)
    (n : ℕ) (z : Space Ω) (i : ℕ) :=
  centered P (v n) ((v n).vector n (f i)) ((v n).vector n (g i)) z

def heatFamily (P : ProbabilityMeasure Ω) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint)
    (n : ℕ) (z : Space Ω) (i : ℕ) :=
  centered P (v n) (torusTranslationIsometry (v n).u ((v n).vector n (f i)))
    (torusTranslationIsometry (v n).u ((v n).vector n (g i))) z

theorem Valid.heat_moved (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hm : MovingProbes m) (f g : ℕ → Endpoint) (n : ℕ)
    (hn : 2 ≤ (v n).N) (hl : (v n).Late) :
    IdentDistrib (atOrigin P v f g n) (heatFamily P v f g n) (supply P) (supply P) := by
  let b := v n
  let F i := b.vector n (f i)
  let G i := b.vector n (g i)
  obtain ⟨hj,hx⟩ := (h n).fine_arc hn hl
  have hh := hj.trans_le (h n).level
  obtain ⟨p,hp⟩ := (h n).record.frozen hh hx
  obtain ⟨hu,hv⟩ := arc_interval hh hx
  have ht := (h n).record.origin.entries hm _ hh (Real.exp_pos b.fine) hu hv p 1 b.u F G
  apply joint_center
  change IdentDistrib (fun z i => (⟪F i,b.field z (G i)⟫_ℂ).re)
    (fun z i => (⟪torusTranslationIsometry b.u (F i),
      b.field z (torusTranslationIsometry b.u (G i))⟫_ℂ).re) _ _
  unfold field
  rw [hp]
  simpa only [one_mul] using ht

theorem heat_sum (h : ∀ n, (v n).Valid W φ L B J rates e K)
    {C H : ℝ} (hd : ∀ n, Ready P (v n) rates C H)
    (f g : ℕ → Endpoint) (T : Finset ℕ) (r : T → ℚ) (n : ℕ) :
    (fun z => ∑ i : T, (r i : ℝ)*atOrigin P v f g n z i) =
      centeredKernelStatistic (supply P) (physicalFullKernelCellPairing
        (peeling (v n).fine) (v n).field
        (Endpoint.tensor f g (fun i => Real.exp_pos (v i).x) T r n) univ) := by
  let b := v n
  let X (i : T) (z : Space Ω) := (⟪b.vector n (f i),b.field z (b.vector n (g i))⟫_ℂ).re
  have he : physicalFullKernelCellPairing (peeling b.fine) b.field
      (Endpoint.tensor f g (fun i => Real.exp_pos (v i).x) T r n) univ =
      fun z => ∑ i : T, (r i : ℝ)*X i z := by
    funext z
    unfold Endpoint.tensor
    rw [physicalFullKernelCellPairing_tensorTest_eq_heatPair]
    rfl
  obtain ⟨c,hc⟩ := (h n).field_bound (hd n).length (hd n).late
  obtain ⟨k⟩ := (hd n).kernel
  have hi (i : T) : Integrable (X i) (supply P) := by
    let F := b.vector n (f i)
    let G := b.vector n (g i)
    have hm : Measurable (X i) := Complex.continuous_re.measurable.comp
      ((innerSL ℂ F).measurable.comp (k.meas G))
    refine (integrable_const (‖F‖*(c*‖G‖))).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm F _).trans
      (mul_le_mul_of_nonneg_left (((b.field z).le_opNorm G).trans
        (mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _))) (norm_nonneg _)))
  rw [he]
  funext z
  exact (centeredKernelStatistic_weighted_finset_sum Finset.univ
    (fun i : T => (r i : ℝ)) X (fun i _ => hi i) z).symm

end PointCut.Look
end Critical.Shield.Method
