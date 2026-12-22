import PaperAlignment.CommonAnchorMean

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorLayerUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}

variable (hσ hu) in
theorem Schedule.normalized_anchor (s : Schedule W a n M)
    (ha : U.heat = V.heat) (hs : y.S = z.S) (p : UnitTorus × UnitTorus) (w : Space Ω) (k : ℕ) :
    let Φ := Sync.heat (a.r.pos (k+1)) s.pos
    let T := Screen.multiplication ((sheet W a n k).m w)
    ‖s.anchorInsertion U V (leg U.heat hσ hu y.positive) w p k‖ =
      (q.setup.M/a.r.t (k+1)/y.S) *
      ‖⟪Φ (Shield.Spatial.anchorField U hσ hu p.1 w),
          T (Φ (Shield.Spatial.anchorField V hσ hu p.2 w))⟫_ℂ‖ := by
  intro Φ T
  have hp := y.positive
  have hl : leg V.heat hσ hu z.positive = leg U.heat hσ hu y.positive := by
    have h' (x x' : ℝ) (hx : 0 < x) (hx' : 0 < x') (he : x = x') :
        leg U.heat hσ hu hx = leg V.heat hσ hu hx' := by subst x'; rw [ha]
    exact (h' _ _ _ _ hs).symm
  have ht := a.r.pos (k+1)
  have hc := q.setup.nonneg
  simp only [anchorInsertion,Shield.Spatial.anchorField,legSource,hl,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (div_nonneg hc ht.le),
    Real.norm_of_nonneg (pow_nonneg hp.le 3),show z.S^2 = y.S^2 by rw [hs]]
  unfold Φ T
  field_simp
  ring

theorem Schedule.anchor_insert_absolute (s : Schedule W a n M) (U : Reference y) (V : Reference z)
    (ht : y.s = z.s) (hs : y.S ≤ 1) (p : UnitTorus × UnitTorus)
    (w : Space Ω) (k : ℕ) :
    ‖s.anchorInsertion U V (leg U.heat hσ hu y.positive) w p k‖ ≤
      y.S*(q.setup.M/a.r.t (k+1))*(heatConstant (σ/2)/β)^2 := by
  rw [s.anchor_insert_eq]
  refine anchorCost_initial U V ht w p (anchorLegBound U hσ hu hs) ?_
  rw [s.update,add_sub_cancel_left]
  have hc := (Screen.multiplication_mask _ ((sheet W a n k).range w)).correction_norm
    q.setup.M (a.r.t (k+1)) (Sync.heat (a.r.pos (k+1)) s.pos)
  have hi := a.r.pos (k+1)
  have hh := Screen.CutHeat.of_radius (div_pos hi (sq_pos_of_pos s.pos))
    (show 0 < Real.sqrt (a.r.t (k+1))/20 by positivity)
    (χ_measurable _) (χ_range _) (χ_inner hi)
  have hn : ‖Sync.heat hi s.pos‖ ≤ 1 := hh.contract
  rw [abs_of_nonneg (div_nonneg q.setup.nonneg hi.le)] at hc
  exact hc.trans (mul_le_of_le_one_right (div_nonneg q.setup.nonneg hi.le)
    (pow_le_one₀ (norm_nonneg _) hn))

end Critical.Shield.Reset
