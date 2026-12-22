import Critical.TransitHeatTilePanel
import Critical.TangentSlotNearSchedule

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sensorAwakeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Metric
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable (h : s.Room w)

/-- Only polynomially many cells at any layer can meet the final window
when the restart time and terminal time are polynomially comparable. -/
theorem awake_ball {i : ℕ} {t τ : ℝ} (hj : j ≤ s.grid.k) (ha : h.Activation j τ) (hp : 0 ≤ τ)
    (d : ℕ) (ht : Real.exp t ≤ A^d*Real.sqrt (s.grid.t i)) (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ j*((2*(A^(d+3)+2)+1)^4*τ) ∧
      ∀ z ∉ S, Board.Rest h i j x (A^3*Real.exp t) z := by
  let M := A^(d+3)+2
  have ha₀ := s.pos
  have hM : 0 < M := by unfold M; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun i : Fin (p l).n => x ∈ ball ((p l).center i) (M*r l))
  let U (l : ℕ) := ⋃ i ∈ I₀ l, h.alarmCell l i
  have hm (l) : MeasurableSet (U l) := by
    refine MeasurableSet.biUnion (I₀ l).countable_toSet (fun i _ => ?_)
    exact m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l i
  refine ⟨⋃ l ∈ Finset.range j, U l,MeasurableSet.biUnion (Finset.range j).countable_toSet
    (fun l _ => hm l),?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [show (j:ℝ)*((2*M+1)^4*τ) = ∑ _ ∈ Finset.range j, (2*M+1)^4*τ by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
    refine Finset.sum_le_sum fun l hl => ?_
    have ht := (Finset.mem_range.mp hl).trans_le hj
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (h.alarmCell l i) ≤ τ from ?_)).trans ?_)
    · rw [alarmCell,m.readMask_real]
      exact ha l (Finset.mem_range.mp hl) i
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  · intro z hz l hl u hu
    obtain ⟨hl',hl⟩ := Finset.mem_Ico.mp hl
    by_contra ht'
    apply hz
    refine Set.mem_biUnion (Finset.mem_range.mpr hl)
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ?_)
    · have h₀ : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₂ : Real.exp t ≤ A^d*r l :=
        ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (s.grid.increasing
          (hl'.trans (Nat.le_succ l)) (Nat.succ_le_of_lt (hl.trans_le hj))))
          (pow_nonneg ha₀.le d))
      have h₃ : A^3*Real.exp t ≤ A^(d+3)*r l := by
        rw [pow_add,mul_comm (A^d),mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg ha₀.le _)
      have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
      rw [mem_ball,dist_comm]
      rw [dist_comm u] at hn
      change dist u x ≤ A^3*Real.exp t+r l/10 at hu
      exact (dist_triangle _ u _).trans_lt (by unfold M; linarith only [hu,h₀,h₃,hn])
    · have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 l ((p l).label u)
      apply he.subset
      rw [Method.active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact ht'

theorem awake_cost (K : ℝ) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {l : ℝ}, 0 ≤ l → l ≤ K*A →
      l*((2*(A^(d+3)+2)+1)^4*Real.exp (-(1/50)*A)) ≤ Real.exp (-(1/100)*A) := by
  let k := 1 + (d+3)*4
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ)
    (1/100) (by norm_num)).const_mul (K*7^4)
  rw [mul_zero] at ht
  have h : ∀ᶠ A in atTop, K*7^4*(A^k*Real.exp (-(1/100)*A)) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with A ha hu l hl hb
  have hx : 2*(A^(d+3)+2)+1 ≤ 7*A^(d+3) := by linarith only [one_le_pow₀ ha (n:=d+3)]
  have he := mul_le_mul hb (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 4) (Real.exp_pos (-(1/50)*A)).le)
    (by positivity) (hl.trans hb)
  refine he.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(1/100)*A)).le
  rw [show -(1/50)*A = -(1/100)*A + -(1/100)*A by ring,Real.exp_add]
  rw [show k = 1 + (d+3)*4 by rfl,pow_add,pow_one,pow_mul] at h₁
  linarith only [h₁]

end Room
end Gauge
end Critical.Shield.Method.Vary
