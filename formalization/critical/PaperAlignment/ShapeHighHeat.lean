import PaperAlignment.ShapeHighRegular
import PaperAlignment.ShapePatches

/-! Gaussian Laplace bounds and the later heat comparison. Only the
later cut uses the common support and supremum radius. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighGaussianN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


theorem vary_large_period (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) :
    Tendsto (fun n => 1/Real.exp (v n).x) atTop atTop := by
  obtain ⟨z,_⟩ := (show ∀ᵐ _ ∂(supply P), True from .of_forall fun _ => trivial).exists
  simpa only [one_div,length_eq] using vary_period h hN (fun _ => z)


def vary_rawFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint) (n : ℕ)
    (z : Space Ω) (j : ℕ) :=
  rawAt W (χ n) (v n) (Endpoint.diagonal f g (fun i => Real.exp_pos (v i).x) n j) z

theorem vary_raw_laplace (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (f g : ℕ → Endpoint) :
    Laplace (supply P) (fun n => (v n).N) (budget rates)
      (fun j => Endpoint.target (f j) (g j)) (vary_rawFamily W χ v f g) := by
  let ψ := Endpoint.diagonal f g (fun n => Real.exp_pos (v n).x)
  let i (n : ℕ) := (v n).a.i
  apply Laplace.transfer (X := fun n z j => Alarm.raw (χ n) (Seed.copy W 0) (i n) (ψ n j) z)
    _ (fun n => raw_moved W (χ n) (v n) (ψ n))
  constructor
  · intro s r n θ
    exact (raw_combination (χ n) (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
      (fun j => ψ n j) θ).1
  intro s r θ η hη
  let D := ‖∑ j : s, (r j : ℝ) • Endpoint.target (f j) (g j)‖^2
  have hc := (Endpoint.norm_limit f g (fun n => Real.exp_pos (v n).x)
    (vary_large_period h hN) s r).const_mul (θ^2/2*budget rates)
  have he : θ^2/2*budget rates*D < θ^2*(budget rates*D)/2 + η := by
    linarith only [hη]
  filter_upwards [hc.eventually (gt_mem_nhds he)] with n hn
  let F := ∑ j : s, (r j : ℝ) • ψ n j
  let X (z : Space Ω) := ∑ j : s, (r j : ℝ)*Alarm.raw (χ n) (Seed.copy W 0) (i n) (ψ n j) z
  obtain ⟨ht,ht'⟩ := raw_combination (χ n) (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
    (fun j => ψ n j) θ
  have hz : 0 < mgf X (supply P) (θ*(i n).length) := mgf_pos ht
  have hF := (χ n).norm_integral_smul_test_le (i n).positive F
  have hS : (i n).strength^2 ≤ budget rates :=
    (pow_le_pow_left₀ (i n).coupling_pos.le (h n).record.strength 2).trans (le_max_left _ _)
  apply (Real.log_le_iff_le_exp hz).mp
  apply (div_le_iff₀ (i n).length_pos).mp
  exact ht'.trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (budget_nonneg rates))).trans hn.le)

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighDataN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Alarm.Mass.Force


open TwoLoop.Return.FinitePart

def OnSegment (χ : ℕ → UnitTorusMollifier) (φ ψ : UnitTorusMollifier) :=
  ∀ n : ℕ, ∃ t : ℝ, ∃ hh : t ∈ Icc (0:ℝ) 1, χ n = TwoLoop.Return.FinitePart.segment φ ψ t hh

theorem OnSegment.sub {ψ : UnitTorusMollifier} (h : OnSegment χ φ ψ) (ρ : ℕ → ℕ) :
    OnSegment (χ ∘ ρ) φ ψ := fun n => h (ρ n)

theorem vary_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {b : Look Ω m}, b.N = N → b.Valid W (TwoLoop.Return.FinitePart.segment φ ψ t ht) L B J rates e K → b.Late → Ready P b rates C H := by
  obtain ⟨C,H,hC,hH,hh⟩ := segment_cut_bounds W φ ψ m L B J
  obtain ⟨A,d,hA,hd,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hh,hk,eventually_ge_atTop (2:ℝ)] with N hu hb hn
  intro t ht b he h hl
  subst N
  obtain ⟨hj,hx⟩ := h.fine_arc hn hl
  have hi := hj.trans_le h.level
  have hp : priorSafe b.a P b.index := fun i hu => h.safe i (hu.trans hj)
  obtain ⟨_,hv,hv'⟩ := hb rfl h.record hi.le hx
  have hk := hv' (peeling b.fine) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := h.record.kernel hm hi hx hv hA hd hk
  refine ⟨hn,hl,⟨k⟩,hu ht rfl h.record hi hp hx,?_,?_⟩
  · exact mul_nonneg b.a.i.length_pos.le (variance_nonneg _ _)
  · have hm := (h.past.orders b.index hj b.fine hx).variance h.record k
    exact (mul_comm _ _).trans_le (((le_div_iff₀ b.a.i.length_pos).mp hm).trans (le_max_right _ _))

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighTensorN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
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


theorem Valid.vary_heat_moved (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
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

theorem vary_heat_sum (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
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
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighScreenN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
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

variable {C H : ℝ}

theorem vary_screen_sum (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hd : ∀ n, Ready P (v n) rates C H)
    (hV : Tendsto (fun n => mass P (v n)) atTop (𝓝 V))
    (f g : ℕ → Endpoint) (T : Finset ℕ) (r : T → ℚ) :
    Nonempty (Screened (fun _ => supply P)
      (fun n z => ∑ i : T, (r i : ℝ)*atOrigin P v f g n z i) (fun n => (v n).N)
      V (‖∑ i : T, (r i : ℝ) • Endpoint.target (f i) (g i)‖^2)) := by
  let k n := Classical.choice (hd n).kernel
  let ψ := Endpoint.tensor f g (fun n => Real.exp_pos (v n).x) T r
  have hp := vary_large_period h hN
  obtain ⟨ht,A,hA,hs⟩ := Endpoint.control f g (fun n => Real.exp_pos (v n).x) T r hp
  have hw (n : ℕ) : (k n).weight ((v n).N^(-20:ℝ)*Real.exp (v n).x) ≤ H := by
    rw [show (v n).N^(-20:ℝ)*Real.exp (v n).x = Real.exp (v n).fine from
      (fineTime_eq _ _).symm]
    exact (hd n).patches.1 (k n)
  let d : WideData (supply P) (fun n => (v n).field) (fun n => (v n).N) ψ V
      (‖∑ i : T, (r i : ℝ) • Endpoint.target (f i) (g i)‖^2) :=
    ⟨fun n => radiusTime (v n).fine/16,fun n => peeling _,k,fun n => Real.exp (v n).x,
      fun n => Real.exp_pos _,A,H,⟨hA,hH⟩,hV,ht,hs.mono (fun _ hx => hx.2.2),.of_forall hw⟩
  have hm : Nonempty (WideTiles d) := by
    refine ⟨⟨χ 0,C,A,⟨hc,hA⟩,.of_forall (fun n => exp_le _ (h n).arc),
      hs.mono (fun _ hx => hx.2.1),hs.mono (fun _ hx => hx.1),.of_forall fun n => ?_⟩⟩
    have hh := (hd n).patches.2 (ψ n)
    rw [show Real.exp (v n).fine = (v n).N^(-20:ℝ)*Real.exp (v n).x from
      fineTime_eq _ _] at hh
    exact hh
  have he : (fun n z => ∑ i : T, (r i : ℝ)*atOrigin P v f g n z i) = d.value := by
    funext n
    exact vary_heat_sum h hd f g T r n
  rw [he]
  exact (Classical.choice hm).screened hN
    (fun n => (h n).field_bound (hd n).length (hd n).late)

theorem vary_heat_laplace (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (hm : MovingProbes m)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hd : ∀ n, Ready P (v n) rates C H)
    (hV : Tendsto (fun n => mass P (v n)) atTop (𝓝 V)) (f g : ℕ → Endpoint) :
    Laplace (supply P) (fun n => (v n).N) (budget rates)
      (fun j => Endpoint.target (f j) (g j)) (heatFamily P v f g) := by
  have hh : V ∈ Icc 0 (budget rates) :=
    isClosed_Icc.mem_of_tendsto hV (.of_forall fun n => (hd n).compact)
  refine Laplace.transfer (X := atOrigin P v f g) ?_
    (fun n => Valid.vary_heat_moved h hm f g n (hd n).length (hd n).late)
  exact Laplace.screened (μ := supply P) (X := atOrigin P v f g)
    (f := fun j => Endpoint.target (f j) (g j))
    hN hh.1 hh.2 (vary_screen_sum h hN hc hH hd hV f g)

end PointCut.Look
end Critical.Shield.Method
end
