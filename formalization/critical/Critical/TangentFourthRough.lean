import Critical.OriginJetMajorant
import Critical.TangentFourthLinear
import Critical.TangentFourthMoments

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockRoughFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.Difference.Fourth (iter iter_add iter_sub iter_scale diff Control Estimate
  cost_steps steps steps_zero)
open Shield.Method.Vary.Gauge.Shot (Paid)
variable {U V L : Ω → I → ℝ} {a : ℝ} {S : Set Ω}

theorem paid_major {f : Ω → ℝ} (h : Paid P f A) :
    Major P E 1 (fun z => |f z|) A := by
  obtain ⟨F,hi,hb,hh⟩ := h
  have hn := hh.mono fun _ hz => (abs_nonneg _).trans hz
  have he := (integral_nonneg_of_ae hn).trans hb
  refine ⟨he,fun z => ‖F z‖,hi.aestronglyMeasurable.norm,?_,fun _ => norm_nonneg _,
    (ae_restrict_of_ae (s := E) hh).mono fun _ hz => hz.trans (le_abs_self _)⟩
  have hx : ∫ z, ‖F z‖ ∂μ = ∫ z, F z ∂μ :=
    integral_congr_ae (hn.mono (fun _ hz => Real.norm_of_nonneg hz))
  rw [Nat.cast_one,eLpNorm_norm,eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hi,hx]
  exact ENNReal.ofReal_le_ofReal hb

theorem cost_one (d : I) (hd : d ≠ 0) : 1 ≤ cost d := by
  have hu : 1 ≤ (steps d:ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (mt steps_zero hd))
  rw [cost_steps]
  exact one_le_mul_of_one_le_of_one_le (by linarith only [Real.two_le_pi]) hu

theorem rough_iter (ds : List I) {f : I → ℝ} (ha : 0 ≤ A) (hf : ∀ k, |f k| ≤ A)
    (k : I) : |iter ds f k| ≤ 2^ds.length * A * tariff ds := by
  induction ds generalizing f A with
  | nil => simpa [iter,tariff] using hf k
  | cons d ds ih =>
    have hd := cost_nonneg d
    have hh (l) : |diff d f l| ≤ 2*A*cost d := by
      by_cases hk : d = 0
      · simp only [diff,hk,add_zero,sub_self,abs_zero]
        exact mul_nonneg (by positivity) (cost_nonneg _)
      · exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans
          ((two_mul _).symm.le.trans (le_mul_of_one_le_right (by positivity) (cost_one d hk))))
    refine (ih (by positivity : 0 ≤ 2*A*cost d) hh).trans_eq ?_
    rw [List.length_cons,pow_succ,show tariff (d::ds) = cost d*tariff ds from rfl]
    ring

namespace Fourth

theorem rough {f : Ω → ℝ} (hw : 0 < w) (hf : Paid P f A)
    (hu : ∀ z k, |U z k| ≤ |f z|) : Fourth P E w (16*A/w^4) U := by
  have h := paid_major (E := E) hf
  have ha := h.1
  refine ⟨by positivity,?_⟩
  intro ds hd k
  have hh := tariff_nonneg ds
  refine (h.scale (by positivity : 0 ≤ 2^ds.length*tariff ds)).mono
    (le_of_eq ?_) (.of_forall fun z => ?_)
  · unfold price
    rw [hd]
    field_simp
    ring
  · exact (rough_iter ds (abs_nonneg _) (hu z) k).trans_eq (by ring)

theorem either (h : Fourth P E w A U) (g : Fourth P E w B V)
    (hl : ∀ᵐ z ∂(μ).restrict E, L z = U z ∨ L z = V z) :
    Fourth P E w (A+B) L := by
  refine ⟨add_nonneg h.pos g.pos,?_⟩
  intro ds hd k
  rw [price_add]
  refine ((h.bound ds hd k).add (g.bound ds hd k)).mono le_rfl (hl.mono ?_)
  intro z hz
  rcases hz with hz|hz
  · rw [hz]; exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [hz]; exact le_add_of_nonneg_left (abs_nonneg _)

theorem constant {U : Ω → I → ℝ} (h : ∀ z k, U z k = U z 0) :
    Fourth P E w 0 U := by
  refine ⟨le_rfl,?_⟩
  intro ds hd k
  have he (z) : iter ds (U z) k = 0 := by
    cases ds with
    | nil => simp at hd
    | cons d ds =>
      have hh := rough_iter ds (le_rfl : (0:ℝ) ≤ 0)
        (f := diff d (U z)) (fun l => by rw [diff,h z (l+d),h z l,sub_self,abs_zero]) k
      simpa only [mul_zero,zero_mul,abs_nonpos_iff] using hh
  simp only [he,abs_zero,price,zero_mul]
  exact Major.fixed (by decide) le_rfl

theorem shut (h : Fourth P E w A U) (S : Set Ω) : Fourth P E w A (S.indicator U) := by
  rw [← add_zero A]
  refine h.either (constant (U := fun _ _ => 0) (fun _ _ => rfl)) (.of_forall fun z => ?_)
  by_cases hz : z ∈ S
  · exact Or.inl (Set.indicator_of_mem hz _)
  · exact Or.inr (by simp [hz]; rfl)

end Fourth

theorem Rows.hot (hw : 0 ≤ w) (hs : MeasurableSet S) (hx : Rows P E 2 4 w A X) :
    Fourth P E w (16*A*Real.sqrt ((μ).real S)) (S.indicator fun z => entry (X z) 1) := by
  classical
  let V := fun z => if z ∈ S then (1:Op) else 0
  have hh : Rows P E 2 4 w (Real.sqrt ((μ).real S)) V := by
    refine Rows.commuting (by decide) hw (Real.sqrt_nonneg _) ?_ ?_
    · intro z d
      unfold V
      split <;> simp [Modulation.bracket]
    · intro k
      let f := S.indicator (fun _ => (1:ℝ))
      have he' : (fun z => f z ^ 2) = f := by
        ext z
        by_cases hz : z ∈ S <;> simp [f,hz]
      apply of_tested
      refine ⟨f,⟨Real.sqrt_nonneg _,?_,measurable_const.indicator hs,?_,?_⟩,?_⟩
      · intro z
        by_cases hz : z ∈ S <;> simp [f,hz]
      · rw [he']
        exact (integrable_const (1:ℝ)).indicator hs
      · rw [he',Real.sq_sqrt measureReal_nonneg]
        unfold f
        rw [integral_indicator hs,
          setIntegral_const,smul_eq_mul,mul_one]
      · intro z
        by_cases hz : z ∈ S <;> simp [V,f,hz,(torusOperatorMode_orthonormal 1).norm_eq_one]
  refine (hx.fourth hw hh).transfer (.of_forall fun z => ?_)
  funext k
  by_cases hz : z ∈ S <;> simp [entry,V,hz]

end Critical.Trajectory.FirstContact.Outer.Block

