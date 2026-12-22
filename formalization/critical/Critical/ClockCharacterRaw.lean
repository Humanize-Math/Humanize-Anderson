import Critical.ClockCharacterSlot

/-! Unnormalized spectral observables at a rapid insertion. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




open Quadrature Return.Difference

variable {U E : Z → UnitTorusOperator} {G : KineticMatrix} {N H : ℝ}

def first (μ : Measure Z) (V : Z → UnitTorusOperator) (G : KineticMatrix) (x : ℝ) (k : Grid 4) :=
  Stable.damp G k x/(1+axisValue G k)*firstDiff μ V k / radiusTime x

def second (μ : Measure Z) (V : Z → UnitTorusOperator) (G : KineticMatrix) (x : ℝ)
    (k m : Grid 4) :=
  Stable.damp G k x * secondDiff μ V k m / radiusTime x

def third (μ : Measure Z) (V : Z → UnitTorusOperator) (G : KineticMatrix) (x : ℝ) (k : Grid 4) :=
  gauss G (radiusTime x) (1/2) k * Mass.component μ V k / radiusTime x

structure Charges (μ : Measure Z) (V U : Z → UnitTorusOperator) (G : KineticMatrix)
    (x N : ℝ) : Prop where
  mass : |PairHeat.charge μ V-PairHeat.charge μ U| ≤ chargeFee N
  single : ∀ k, |first μ V G x k| ≤ 1 ∧ |first μ V G x k-first μ U G x k| ≤ chargeFee N
  double : ∀ k i j, let m := direction i j
    |second μ V G x k m| ≤ 1 ∧ |second μ V G x k m-second μ U G x k m| ≤ chargeFee N
  cubic : ∀ k, |third μ V G x k| ≤ 1/N ∧ |third μ V G x k-third μ U G x k| ≤ chargeFee N

theorem zero_cont (x : ℝ) (k : Grid 4) : Continuous (zeroTest x k) :=
  (Projection.test_cont k x).comp
    ((continuous_apply (0,false)).prodMk (continuous_apply (1,true)))

theorem second_cont (x : ℝ) (k m : Grid 4) : Continuous (secondTest x k m) :=
  ((Projection.read_cont k x).comp
    ((continuous_apply (0,false)).prodMk (continuous_apply (1,true)))).mul
  ((Projection.test_cont m x).comp
    ((continuous_apply (1,false)).prodMk (continuous_apply (0,true))))

theorem project {n : ℕ} {Y F U : Ends (Fin n) → ℂ} {b f u J : ℝ}
    (hb : 0 ≤ b) (hF : Continuous F) (hy : Continuous Y) (hu : Continuous U)
    (hf : (∫ z, F z*Y z) = (f:ℂ)) (hg : (∫ z, F z*U z) = (u:ℂ))
    (h₁ : b*‖∫ z, F z*Y z‖ ≤ radiusTime x*H)
    (h₂ : b*‖∫ z, F z*(Y z-U z)‖ ≤ radiusTime x*J) :
    |b*f/radiusTime x| ≤ H ∧ |b*f/radiusTime x-b*u/radiusTime x| ≤ J := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  have hi := (hF.mul hy).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := (hF.mul hu).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hp := Mass.pos x
  simp only [mul_sub] at h₂
  rw [integral_sub hi hj,hf,hg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₂
  rw [hf,Complex.norm_real,Real.norm_eq_abs] at h₁
  rw [← sub_div,← mul_sub]
  simp only [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg hb,div_le_iff₀ hp]
  exact ⟨h₁.trans_eq (mul_comm _ _),h₂.trans_eq (mul_comm _ _)⟩

theorem collect (hG : matrixCube G (1/8)) (hx : radiusTime x ≤ 1)
    (h : Inputs V D a x) (h' : Inputs U E a x)
    (hs : Stationary μ V x) (hs' : Stationary μ U x)
    (he : ∀ k, covariance μ V 0 (-k) = covariance μ V 0 k)
    (he' : ∀ k, covariance μ U 0 (-k) = covariance μ U 0 k)
    (hb₂ : Bounds (tensor (I := Fin 2) μ V x) x 1)
    (hd₂ : Bounds (fun z => tensor (I := Fin 2) μ V x z - tensor μ U x z) x (chargeFee N))
    (hb₃ : Bounds (tensor (I := Fin 3) μ V x) x (1/N))
    (hd₃ : Bounds (fun z => tensor (I := Fin 3) μ V x z - tensor μ U x z) x (chargeFee N)) :
    Charges μ V U G x N := by
  refine ⟨Projection.pair_charge h h' hd₂.mass,?_,?_,?_⟩
  · intro k
    have hk : 0 ≤ axisValue G k := form_nonneg hG _
    exact project (show 0 ≤ Stable.damp G k x/(1+axisValue G k) from div_nonneg (Real.exp_pos _).le (by positivity)) (zero_cont x k)
      (h.tensor_cont μ) (h'.tensor_cont μ) (first_diff h hs k (he k)) (first_diff h' hs' k (he' k))
      (hb₂.first hG k) (hd₂.first hG k)
  · intro k i j m
    exact project (show 0 ≤ Stable.damp G k x from (Real.exp_pos _).le) (second_cont x k m)
      (h.tensor_cont μ) (h'.tensor_cont μ) (second_diff h hs m k) (second_diff h' hs' m k)
      (hb₂.second hG hx k i j) (hd₂.second hG hx k i j)
  · intro k
    exact project (show 0 ≤ gauss G (radiusTime x) (1/2) k from (Real.exp_pos _).le)
      (test_cont x (triple k)) (h.tensor_cont μ) (h'.tensor_cont μ)
      (triple_mass h hs k) (triple_mass h' hs' k) (hb₃.third hG k) (hd₃.third hG k)

end Critical.TwoLoop.Physical.Character
