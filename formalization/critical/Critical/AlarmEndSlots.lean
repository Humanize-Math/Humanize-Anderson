import Critical.AlarmEndCluster
import Critical.ContactClusterAll
import Critical.JointOffTapeRead
import FixedMass.PhysicalCumulantJumpPointwise

/-! Transfer from a deterministic locality estimate for the actual
regularized field to the connected cumulants of the random tape. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Method.Cluster
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endSlotsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {n j : ℕ} {w γ H A : ℝ}

def samples (F : Tape j → OffBall.Test) (z : Ends (Fin n)) (i : Fin n) (u : Tape j) : ℂ :=
  F u (z (i,false), z (i,true))

theorem sample_slots {F : Tape j → OffBall.Test} (hf : Measurable (OffBall.Source.joint F))
    (h : OffBall.Source.Local F w H γ) (hw : 0 < w) (hh : 0 ≤ H) (hg : 0 < γ)
    (ha : 32*Real.pi ≤ A) (z : Ends (Fin n)) :
    Method.Cluster.Slots (samples F z) (fun i => z (i,false)) (fun i => z (i,true))
      w (A*w) (2*H/w^6) (γ/(32*Real.pi)) := by
  have hp : (1:ℝ) ≤ 32*Real.pi := by linarith [Real.two_le_pi]
  have hγ : γ/(32*Real.pi) ≤ γ := div_le_self hg.le hp
  have hB : 2*H/w^6 = H*w⁻¹^6 + H*w⁻¹^6 := by rw [inv_pow]; ring
  constructor
  · intro i
    exact Complex.measurable_ofReal.comp
      (hf.comp ((measurable_const (a := (z (i,false),z (i,true)))).prodMk measurable_id))
  · intro i u
    rw [samples,Complex.norm_real,Real.norm_eq_abs,hB]
    exact (h.decay u _ _).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hγ (by positivity))))
        (Real.exp_pos _).le (by positivity))
  · intro R hr i u v huv
    have hr' : w ≤ R/(32*Real.pi) := by
      rw [le_div_iff₀ (by positivity : 0 < 32*Real.pi),mul_comm]
      exact (mul_le_mul_of_nonneg_right ha hw.le).trans hr
    rw [samples,samples,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hB]
    by_cases hnear : dist (z (i,true)) (z (i,false)) ≤ R/(32*Real.pi)
    · have hR : 0 < R := lt_of_lt_of_le (mul_pos (by linarith only [hp,ha]) hw) hr
      exact (h.near R hr' (z (i,false)) u v huv _ _
        (by rw [dist_self]; exact hw.le.trans hr') hnear).trans
        (mul_le_mul (le_add_of_nonneg_right (by positivity))
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hγ (by positivity))))
          (Real.exp_pos _).le (by positivity))
    have hfar := le_of_not_ge hnear
    rw [dist_comm] at hfar
    have he := Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfar hw.le) hg.le))
    rw [show γ * (R / (32 * Real.pi) / w) = γ/(32*Real.pi)*(R/w) by ring] at he
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add
      ((h.decay u _ _).trans (mul_le_mul_of_nonneg_left he (by positivity)))
      ((h.decay v _ _).trans (mul_le_mul_of_nonneg_left he (by positivity))))

def tally (A H γ : ℝ) (n : ℕ) :=
  Method.Cluster.Slots.prefactor (Fin n) A (γ/(32*Real.pi)) * (2*H)^n

def pace (γ : ℝ) := γ/(32*Real.pi)/44

theorem tally_nonneg (hh : 0 ≤ H) (A γ : ℝ) (n : ℕ) : 0 ≤ tally A H γ n :=
  mul_nonneg (Method.Cluster.Slots.prefactor_nonneg _ _ _) (by positivity)

theorem pace_pos (hg : 0 < γ) : 0 < pace γ := by unfold pace; positivity

theorem spread_samples {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {T : Z → Tape j} (ht : Measurable T) (hs : SpatialSplit μ T (A*w))
    {F : Tape j → OffBall.Test} (hf : Measurable (OffBall.Source.joint F))
    (h : OffBall.Source.Local F w H γ) (hw : 0 < w) (hh : 0 ≤ H) (hg : 0 < γ)
    (ha : 32*Real.pi ≤ A) (hn : n ≤ 4) :
    Spread (n := n) (pace γ) w (tally A H γ n)
      (fun z => uvOrderedCumulant μ (fun i => samples F z i ∘ T)) := by
  rintro z ⟨i,u⟩ ⟨k,v⟩
  have hu : 0 < A := lt_of_lt_of_le (by positivity) ha
  have e := (sample_slots hf h hw hh hg ha z).every hw (by positivity)
    (by positivity) hu hs ht i k (!u) (!v)
  dsimp only at e
  rw [show (if (!u) = true then z (i,false) else z (i,true)) = z (i,u) by cases u <;> rfl,
      show (if (!v) = true then z (k,false) else z (k,true)) = z (k,v) by cases v <;> rfl,
      Fintype.card_fin,div_pow,← pow_mul,← mul_div_assoc] at e
  refine e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by positivity))))
      (div_nonneg (tally_nonneg hh A γ n) (by positivity)))
  have ht' : Method.Cluster.Slots.span (Fin n) ≤ 44 := by
    rw [Method.Cluster.Slots.span,Fintype.card_fin]
    have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (Method.Cluster.Slots.span_pos _) ht'

end Critical.Shield.Alarm.Mass.Force
