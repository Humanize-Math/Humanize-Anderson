import Critical.ClockDiagonalLaw

/-! Common pointwise and quadratic mean bounds for all Fourier probes on a fixed strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : g.Shot y)


theorem obs_cost (k : Grid 4) (F : Operator) : |obs k F| ≤ ‖F‖ := by
  let e := torusOperatorMode 1 k
  have he : ‖e‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  change |(⟪e,F e⟫_ℂ).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [he,one_mul]
  exact (F.le_opNorm e).trans_eq (by rw [he,mul_one])

theorem uniform_mode :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Grid 4, ∀ w : Input, ∀ z, |p.observedMode k w z| ≤ C := by
  let M := q.setup.potential/g.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound g.startTime_pos.le
  let T := RealAxis.HeatSymbol.time (-y)/β
  have ht : 0 ≤ T := div_nonneg (RealAxis.HeatSymbol.time_pos _).le q.beta.le
  refine ⟨M+M*T*M,by positivity,?_⟩
  intro k w z
  by_cases h : g.Room w
  · rw [p.mode_eq k h]
    let c := h.contact p.bound p.arc
    have hv : ‖c.b.V z‖ ≤ M := h.bounded p.bound _
    have hr : ‖c.G z‖ ≤ T := (c.solve z).choose_spec.2
    exact (obs_cost _ _).trans ((norm_add_le _ _).trans
      (add_le_add (by rw [norm_neg];exact hv)
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hv hr (norm_nonneg _) hm)) hv (norm_nonneg _) (by positivity)))))
  rw [observedMode,dif_neg h,abs_zero]
  positivity

theorem mode_finite (k : Grid 4) (w : Input) : Integrable (p.observedMode k w) ν₀ := by
  obtain ⟨C,_,h⟩ := p.uniform_mode
  exact (integrable_const C).mono' (p.mode_meas k w).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact h k w z)

theorem mode_majorant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, g.Room w → g.Room u →
      ∃ D : (ℕ → Ω) → ℝ, Integrable (fun z => D z ^ 2) ν₀ ∧
        (∫ z, D z ^ 2 ∂ν₀) ≤ C*dist w u ^ 2 ∧
        ∀ k z, |p.observedMode k w z - p.observedMode k u z| ≤ D z := by
  obtain ⟨K,hK,hs⟩ := g.start_square
  let M := q.setup.potential/g.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound g.startTime_pos.le
  let T := RealAxis.HeatSymbol.time (-y)/β
  have ht : 0 ≤ T := div_nonneg (RealAxis.HeatSymbol.time_pos _).le q.beta.le
  let L := T*(8*(1+M*T)+T)
  have hl : 0 ≤ L := by unfold L; positivity
  let V := M+1
  let U := V + 2*(2*V*(T+L))*V
  let j := g.grid.firstFace y
  obtain ⟨C,hC,hc⟩ := m.phase_change W g.grid g.rolling_good.2.1.1 j hm
  let H := U*C
  refine ⟨H^2*K,by positivity,?_⟩
  intro w u h f
  obtain ⟨D,hi,hd,hv⟩ := hs h f
  refine ⟨fun z => H*D z,?_,?_,?_⟩
  · simp only [mul_pow]
    exact hi.const_mul (H^2)
  · simp only [mul_pow]
    rw [integral_const_mul,mul_assoc (H^2) K]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  intro k z
  let d := h.contact p.bound p.arc
  let e := f.contact p.bound p.arc
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist f i k).trans (hv z).1
  have hp := mul_nonneg (zero_le_one.trans hC) h₀
  have hv₁ : ‖d.b.V z‖ ≤ M := h.bounded p.bound _
  have hv₂ : ‖e.b.V z‖ ≤ M := f.bounded p.bound _
  have h₂ : ‖d.b.V z - e.b.V z‖ ≤ C*D z :=
    hc (restore W z) h.cube f.cube h.source f.source rfl rfl
      (h.stages p.bound _) (f.stages p.bound _) h₀ h₁ (hv z).2
  have hg : Lens.Pair (C*D z) (T+L) (d.G z) (e.G z) :=
    Lens.Pair.fit (d.solve z).choose_spec.2 (e.solve z).choose_spec.2
      (VaryMatrix.inverse_lip (d:=d.b) (e:=e.b) (z:=z)
        h.cube f.cube (h.kinetic_stage j) (f.kinetic_stage j)
        hp (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC))
        h₂ hv₂ (d.inverse z) (e.inverse z)
        (d.solve z).choose_spec.2 (e.solve z).choose_spec.2) hp hl
  have hV : Lens.Pair (C*D z) V (d.b.V z) (e.b.V z) :=
    Lens.Pair.fit hv₁ hv₂ (h₂.trans_eq (one_mul _).symm) hp zero_le_one
  have he : Lens.Pair (C*D z) U (d.field z) (e.field z) :=
    hV.neg.add ((hV.mul hg).mul hV)
  change _ ≤ U*C*D z
  rw [p.mode_eq k h,p.mode_eq k f,← map_sub,mul_assoc U C]
  exact (obs_cost k _).trans he.cost

theorem mode_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, g.Room w → g.Room u →
      ∀ k, Integrable (fun z => (p.observedMode k w z - p.observedMode k u z)^2) ν₀ ∧
        (∫ z, (p.observedMode k w z - p.observedMode k u z)^2 ∂ν₀) ≤ C * dist w u ^ 2 := by
  obtain ⟨C,hC,h⟩ := p.mode_majorant
  refine ⟨C,hC,?_⟩
  intro w u hw hu k
  obtain ⟨D,hi,hd,hv⟩ := h hw hu
  have hb (z : ℕ → Ω) : (p.observedMode k w z - p.observedMode k u z)^2 ≤ D z^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv k z) _
  have hx : Integrable (fun z => (p.observedMode k w z - p.observedMode k u z)^2) ν₀ := by
    refine hi.mono' ?_ (.of_forall fun z => ?_)
    · exact (((p.mode_meas k w).sub (p.mode_meas k u)).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  exact ⟨hx,(integral_mono hx hi hb).trans hd⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
