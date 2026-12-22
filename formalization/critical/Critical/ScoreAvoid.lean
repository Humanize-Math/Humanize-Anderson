import Critical.ScoreInterleave
import Critical.AlarmTestingExclusion

/-! A sequence of failed scores with probability larger than the desired
exponential rate has a subsequence avoiding each paid exception. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ}


theorem avoid (hr : T+1 ≤ Alarm.rate M) (h : Tendsto (length v) atTop atTop)
    (F : ℕ → Set (Space Ω))
    (hf : ∀ n, Real.exp (-(T*length v n)) < (supply P).real (F n)) (b : Faults v M) :
    ∃ (ρ : ℕ → ℕ) (z : ℕ → Space Ω), StrictMono ρ ∧ b.Skips ρ z ∧ ∀ n, z n ∈ F (ρ n) := by
  classical
  let R (n) := Real.exp (-((T+1)*length v n))
  have hs (i : ℕ) : ∀ᶠ n in atTop, (supply P).real (b.bad i n) ≤ R n := by
    obtain ⟨a,ha,hh⟩ := b.negligible i
    filter_upwards [hh] with n hn
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hu
    exact hu.trans (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right (hr.trans ha.le) (v n).p.i.length_pos.le)))
  have he (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ ∃ z ∈ F n, ∀ i ≤ k, z ∉ b.bad i n := by
    obtain ⟨n,hn,hu,hh⟩ := ((eventually_ge_atTop k).and
      ((h.eventually_ge_atTop k).and (eventually_all.mpr fun i : Fin (k+1) => hs i))).exists
    refine ⟨n,hn,?_⟩
    have hu' : (supply P).real (⋃ i : Fin (k+1), b.bad i n) ≤ ((k:ℝ)+1)*R n := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
        (s := Finset.univ) (g := fun _ => R n) fun i _ => hh i).trans_eq ?_)
      simp
    have hv : ((k:ℝ)+1)*R n ≤ Real.exp (-(T*length v n)) := by
      refine (mul_le_mul_of_nonneg_right ((add_le_add_right hu 1).trans
        (Real.add_one_le_exp _)) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
    apply Classical.byContradiction
    intro hfail
    push_neg at hfail
    refine (not_le.mpr (hf n)) ((measureReal_mono ?_).trans (hu'.trans hv))
    intro z hz
    obtain ⟨i,hi,he⟩ := hfail z hz
    exact mem_iUnion.mpr ⟨⟨i,Nat.lt_succ.mpr hi⟩,he⟩
  choose r hr z hz he using he
  obtain ⟨ρ,hρ,hh⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hr tendsto_id)
  refine ⟨r ∘ ρ,z ∘ ρ,hh,?_,fun n => hz (ρ n)⟩
  intro i
  filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
  exact he _ _ hn

end Critical.Shield.Alarm.Selection

