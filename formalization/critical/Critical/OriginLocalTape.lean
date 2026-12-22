import Critical.OriginLocalInput
import Critical.LocalRefreshInput

/-! The same independence holds after restoring the scalar noise
and collecting all previous auxiliary random fields. -/
noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : ℕ → Cutoff) {j : ℕ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

def restriction (E : Set UnitTorus) (u : ℕ → Tape j) :=
  fun l n => part E (u n l)

theorem restriction_meas (E : Set UnitTorus) :
    Measurable (restriction (j:=j) E) :=
  measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun n =>
    (part_measurable E).comp ((measurable_pi_apply l).comp (measurable_pi_apply n))

def samples (j : ℕ) (z : ℕ → Ω) (n : ℕ) :=
  m.restoredTape W φ (i n) r j z

theorem samples_meas (j : ℕ) : Measurable (samples W φ m r i j) :=
  measurable_pi_lambda _ fun n => m.restoredTape_meas W φ (i n) r j

theorem samples_raw (j : ℕ) :
    ∀ᵐ z ∂μ, ∀ n : ℕ, samples W φ m r i j z n = m.raw W φ (i n) r j z := by
  refine ae_all_iff.mpr fun n => ?_
  have he (l : Fin (j+2)) :
      ∀ᵐ z ∂μ, samples W φ m r i j z n l = m.raw W φ (i n) r j z l := by
    rcases l with ⟨k,hk⟩
    cases k with
    | zero =>
      filter_upwards [Seed.copy_sample W φ 0 (i n).positive] with z hz
      exact (restore_field W φ (i n) z).trans hz
    | succ k =>
      filter_upwards [Seed.copy_sample W m.d.φ (k+1) (Real.sqrt_pos.mpr (r.pos (k+1)))] with z hz
      exact hz
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact funext hz

theorem samples_independent (hj : j < r.k) (x y : UnitTorus) (hr : 0 ≤ R)
    (hu : ∀ n, m.padding φ (i n) r j ≤ D) (hd : 2*(R+D) < dist x y) :
    IndepFun (restriction (testing R x) ∘ samples W φ m r i j)
      (restriction (testing R y) ∘ samples W φ m r i j) μ := by
  let f (l : Fin (j+2)) (ω : ℕ → Ω) := ω l.val
  let g (l : Fin (j+2)) (z : Ω) (n : ℕ) :=
    (m.probeAt φ l.val).sample W (scaleAt (i n) r l.val) z
  let p (x : UnitTorus) (u : ℕ → FieldSample) := fun n => part (testing R x) (u n)
  have hg (l) : Measurable (g l) :=
    measurable_pi_lambda _ (fun n => (m.probeAt φ l.val).measurable_sample _ _)
  have hf : iIndepFun f μ := (Seed.projections_independent P).precomp Fin.val_injective
  let F (l) := g l ∘ f l
  have hm (l) : Measurable (F l) := (hg l).comp (measurable_pi_apply _)
  have hp (x) : Measurable (p x) :=
    measurable_pi_lambda _ fun n => (part_measurable _).comp (measurable_pi_apply n)
  have hhi (l) : IndepFun (p x) (p y) ((μ).map (F l)) := by
    unfold F
    rw [← Measure.map_map (hg l) (Seed.projection P l.val).measurable,
      (Seed.projection P l.val).map_eq]
    letI : IsProbabilityMeasure ((P : Measure Ω).map (g l)) := isProbabilityMeasure_map (hg l).aemeasurable
    rw [indepFun_iff_map_prod_eq_prod_map_map (hp x).aemeasurable (hp y).aemeasurable,
      Measure.map_map ((hp x).prodMk (hp y)) (hg l),
      Measure.map_map (hp x) (hg l),Measure.map_map (hp y) (hg l)]
    exact (indepFun_iff_map_prod_eq_prod_map_map ((hp x).comp (hg l)).aemeasurable
      ((hp y).comp (hg l)).aemeasurable).mp
      (regional_path W (m.probeAt φ l.val) (fun n => scaleAt_pos (i n) r l.val) x y hr
        (fun n => (m.scaleAt_bound φ (i n) r j hj l).trans (hu n)) hd)
  have hi := independent_paths hm (hf.comp g hg) (hp x) (hp y) hhi
  have he (x) : (fun z l => p x (F l z)) =ᵐ[μ]
      restriction (testing R x) ∘ samples W φ m r i j := by
    filter_upwards [samples_raw W φ m r i j] with z hz
    rw [Function.comp_apply,funext hz]
    rfl
  exact hi.congr (he x) (he y)

end Critical.Shield.Method.Paths
