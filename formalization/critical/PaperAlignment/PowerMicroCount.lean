import PaperAlignment.PowerMicroBand

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial
open scoped Classical

variable {a : Course (Space Ω) m} {D T : ℝ} {z : Space Ω} {x : UnitTorus}

def activeRadii (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (D : ℝ) (z : Space Ω) (x : UnitTorus) :=
  (Finset.range a.r.k).filter fun j =>
    ∃ y, dist x y ≤ D*Real.sqrt (a.r.t (j+1)) ∧ (Reset.sheet W a ⌊a.i.length⌋₊ j).m z y ≠ 0

theorem finite_quarters {τ : ℝ} (hτ : 0 < τ) (T : ℝ) :
    ∃ n : ℕ, ∀ i : ℕ, τ ≤ quarterTime T i → i < n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp (2*T)/τ) (by norm_num : (1:ℝ) < 4)
  refine ⟨n,?_⟩
  intro i hi
  by_contra! hle
  have hh := hn.trans_le (pow_le_pow_right₀ (by norm_num) (hle.trans (Nat.le_succ i)))
  rw [div_lt_iff₀ hτ,mul_comm _ τ,← div_lt_iff₀ (by positivity : 0 < (4:ℝ)^(i+1))] at hh
  exact (not_le.mpr hh) hi

theorem active_subset (hD : 0 ≤ D) (he : a.r.t a.r.k ≤ Real.exp (2*T))
    {n : ℕ} (hn : ∀ i : ℕ, a.τ ≤ quarterTime T i → i < n) :
    activeRadii W a D z x ⊆ band a.r a.τ ∪
      ((Finset.range n).filter (flagged a W a.r.k T (4+2*D) z x)).biUnion
        (fun i => band a.r (stepRadius T i^2)) := by
  intro j hj
  obtain ⟨hjr,y,hd,hz⟩ := Finset.mem_filter.mp hj
  have h : j < a.r.k := Finset.mem_range.mp hjr
  have hp := a.r.pos (j+1)
  have ht := (a.r.increasing (show j+1 ≤ a.r.k from h) le_rfl).trans he
  obtain ⟨i,hl,hr⟩ := first_quarter T hp ht
  by_cases hh : a.r.t (j+1) ≤ 12*a.τ
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hjr,a.r.first _ h,hh⟩))
  have hs : a.τ ≤ quarterTime T i := by
    rw [step_sq] at hr
    linarith only [hh,hr]
  have hw := step_pos T i
  have hy : Real.sqrt (a.r.t (j+1)) ≤ 2*stepRadius T i := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,hr.trans_eq (by ring)⟩
  have hf : flagged a W a.r.k T (4+2*D) z x i := by
    refine ⟨hs,j,h,hl,hr.trans ?_,y,hd.trans ?_,hz⟩
    · exact mul_le_mul_of_nonneg_right (by linarith only [hD]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hy hD).trans (by linarith only [hw])
  refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hn _ hs),hf⟩,?_⟩))
  exact Finset.mem_filter.mpr ⟨hjr,hl,hr.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩

theorem active_count (hD : 0 ≤ D) (he : a.r.t a.r.k ≤ Real.exp (2*T))
    {K : ℕ} (hK : 24 < (1+q.setup.g)^K) {H : ℝ}
    (hc : ∀ n : ℕ, (((Finset.range n).filter (flagged a W a.r.k T (4+2*D) z x)).card:ℝ) ≤ H) :
    ((activeRadii W a D z x).card:ℝ) ≤ (1+H)*K := by
  obtain ⟨n,hn⟩ := finite_quarters ((a.r.pos 0).trans_eq a.r.start) T
  let F := (Finset.range n).filter (flagged a W a.r.k T (4+2*D) z x)
  let G := fun i => band a.r (stepRadius T i ^ 2)
  have hG : (F.biUnion G).card ≤ F.card*K := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (s:=F) (fun i _ => band_count a.r hK (stepRadius T i ^ 2))).trans_eq
      (by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id])
  have hv : (activeRadii W a D z x).card ≤ K + F.card*K :=
    (Finset.card_le_card (active_subset hD he hn)).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (band_count a.r hK a.τ) hG))
  refine (Nat.cast_le.mpr hv).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc n) (Nat.cast_nonneg _))
end Critical.Shield.Method.Vary.Gauge.Room
end
