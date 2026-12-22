import PaperAlignment.CommonMask

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open MatrixSmoothing
variable {σ γ r : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) {p : UnitTorus × UnitTorus}

theorem mask_pair {Z : Type} [MeasurableSpace Z] {n : ℕ} (b : CellsData Z n)
    (w : Z) (x : UnitTorus) (hγ : 0 < γ) (hr : 0 < r)
    {f g : UnitTorusL2} (hC : 0 ≤ C)
    (hf : ∀ᵐ a ∂(volume : Measure UnitTorus), ‖f a‖ ≤ C*shade γ r x a)
    (hg : ∀ᵐ a ∂(volume : Measure UnitTorus), ‖g a‖ ≤ C) :
    ‖⟪f,Screen.multiplication (b.m w) g⟫_ℂ‖ ≤ C^2*markedWeight b γ r x w := by
  let m := b.m w
  let l : C(UnitTorus, ℂ) := ⟨fun a => (m a : ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  rw [L2.inner_def,markedWeight,weight,←integral_const_mul]
  refine norm_integral_le_of_norm_le
    (((m*shade γ r x).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) ?_
  filter_upwards [torusMultiplication_coe l g,hf,hg] with a ha hu hv
  change ‖⟪f a,torusMultiplication l g a⟫_ℂ‖ ≤ C^2*(m a*shade γ r x a)
  rw [ha]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_mul,show l a = (m a:ℂ) from rfl,Complex.norm_real,
    Real.norm_of_nonneg (b.range w a).1]
  exact (mul_le_mul hu (mul_le_mul_of_nonneg_left hv (b.range w a).1)
    (mul_nonneg (b.range w a).1 (norm_nonneg _))
    (mul_nonneg hC (shade_range hγ hr x a).1)).trans_eq (by unfold m; ring)

theorem Schedule.normalized_insertion (s : Schedule W a n M)
    (ha : y.a = z.a) (hs : y.S = z.S) (p : UnitTorus × UnitTorus) (w : Space Ω) (k : ℕ) :
    let Φ := Sync.heat (a.r.pos (k+1)) s.pos
    let T := Screen.multiplication ((sheet W a n k).m w)
    ‖s.legInsertion y z (leg y.a hσ hu y.positive) w p k‖ =
      (q.setup.M/a.r.t (k+1)/y.S) *
      ‖⟪Φ (Shield.Spatial.heatResponse y hσ hu p.1 w),
          T (Φ (Shield.Spatial.heatResponse z hσ hu p.2 w))⟫_ℂ‖ := by
  intro Φ T
  have hp := y.positive
  have hl : leg z.a hσ hu z.positive = leg y.a hσ hu y.positive := by
    have h' (x x' : ℝ) (hx : 0 < x) (hx' : 0 < x') (he : x = x') :
        leg y.a hσ hu hx = leg z.a hσ hu hx' := by subst x'; rw [ha]
    exact (h' _ _ _ _ hs).symm
  have ht := a.r.pos (k+1)
  have hc := q.setup.nonneg
  simp only [legInsertion,Shield.Spatial.heatResponse,legSource,hl,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (div_nonneg hc ht.le),
    Real.norm_of_nonneg (pow_nonneg hp.le 3),show z.S^2 = y.S^2 by rw [hs]]
  unfold Φ T
  field_simp
  ring

end Critical.Shield.Reset
