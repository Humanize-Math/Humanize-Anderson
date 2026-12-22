import Critical.AlarmTestingSamples
import Critical.AlarmMassPotential

/-! Logarithmic evolution for both readings across every arc up to
a visit. The gap comes from the actual origin of the course. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


def tick (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :=
  Real.log (Real.sqrt (b.p.r.t j))

def K (b : Visit (law P : Measure (Space Ω)) scope) (x : ℝ) :=
  green b.p.a (radiusTime x)

def field (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (mode : Bool) (x : ℝ) (ω : Space Ω) : UnitTorusOperator :=
  if mode then effectiveMarked (K b x) (-(b.p.pre j).V ω)
  else effectivePotential (K b x) (-(b.p.pre j).V ω)

def slope (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (mode : Bool) (x : ℝ) (ω : Space Ω) : UnitTorusOperator :=
  let V := field b j false x ω
  let J := field b j true x ω
  let H := connector b.p.a x
  if mode then J*H*V + V*H*J else V*H*V

theorem stamp (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :
    radiusTime (tick b j) = b.p.r.t j := by
  rw [radiusTime,tick,Real.exp_log (Real.sqrt_pos.mpr (b.p.r.pos _)),
    Real.sq_sqrt (b.p.r.pos _).le]

theorem ordered (hj : j ≤ b.j) : tick b j ≤ tick b (j+1) :=
  Real.log_le_log (Real.sqrt_pos.mpr (b.p.r.pos _))
    (Real.sqrt_le_sqrt (b.p.r.step j (hj.trans_lt b.inside)).1)

theorem gap (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hx : x ∈ Icc (tick b j) (tick b (j+1))) (ω : Space Ω) :
    Nonempty (Stage b.p.a ((b.p.pre j).A ω) (radiusTime x) (10*q.setup.δ)) := by
  apply Alarm.stage (b.p.pre j) ω (Mass.pos _) (mul_pos (by norm_num) q.setup.pos)
  refine hr.regular.gap j (hj.trans_lt b.inside) _ ?_ ?_ ω
  · rw [← stamp b j]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.1) _
  · rw [← stamp b (j+1)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) _

theorem principal (hr : b.p.Origin W φ L B) (j : ℕ) :
    (b.p.pre j).ref.D = b.p.a.D := by
  obtain ⟨G,hG,hk,ha⟩ := hr.reference j
  rw [ha,hk,matrixKinetic_eq_heat]

theorem base (hr : b.p.Origin W φ L B) (j : ℕ) (x : ℝ) :
    IsDomainInverse ((b.p.pre j).ref.D +
      (Screen.corr b.p.a (radiusTime x)).toLinearMap.comp UnitTorusDomain.subtype) (K b x) := by
  rw [principal hr j]
  have hi := (b.p.pre j).ref.inv
  rw [principal hr j] at hi
  exact Mass.inverse b.p.a hi

theorem compatible (hr : b.p.Origin W φ L B) {ω : Space Ω}
    (p : Stage b.p.a ((b.p.pre j).A ω) (radiusTime x) (10*q.setup.δ)) :
    IsUnit (1 - (-(b.p.pre j).V ω)*K b x) ∧
    field b j false x ω = -(b.p.pre j).V ω + (b.p.pre j).V ω*p.R*(b.p.pre j).V ω := by
  apply Mass.frozen (base hr j x) p.eqn
  intro u
  change (b.p.pre j).ref.D u + (b.p.pre j).V ω (u:UnitTorusL2) +
      Screen.corr b.p.a (radiusTime x) (u:UnitTorusL2) =
    (b.p.pre j).ref.D u + Screen.corr b.p.a (radiusTime x) (u:UnitTorusL2) +
      (b.p.pre j).V ω (u:UnitTorusL2)
  rw [add_right_comm]

theorem derivative (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hx : x ∈ Icc (tick b j) (tick b (j+1))) (ω : Space Ω) (mode : Bool) :
    HasDerivAt (fun t => field b j mode t ω) (slope b j mode x ω) x := by
  obtain ⟨p⟩ := gap hr hj hx ω
  have hu := (compatible hr p).1
  cases mode
  · exact effective_potential_derivative (deriv_green b.p.a x) hu
  · simp only [slope,field,K,Bool.false_eq_true,if_false,if_true]
    exact effective_marked_derivative (deriv_green b.p.a x) hu

theorem continuous (hr : b.p.Origin W φ L B) (hj : j ≤ b.j) (ω : Space Ω) (mode : Bool) :
    ContinuousOn (fun t => field b j mode t ω) (Icc (tick b j) (tick b (j+1))) :=
  HasDerivAt.continuousOn (fun _ hx => derivative hr hj hx ω mode)

theorem regular (hr : b.p.Origin W φ L B) (hj : j ≤ b.j) (ω : Space Ω) (mode : Bool) :
    ContinuousOn (fun t => slope b j mode t ω) (Icc (tick b j) (tick b (j+1))) := by
  have h := continuous hr hj ω false
  have g := continuous hr hj ω true
  have hc := (continuous_connector b.p.a).continuousOn (s := Icc (tick b j) (tick b (j+1)))
  cases mode
  · exact (h.mul hc).mul h
  · exact ((g.mul hc).mul h).add ((h.mul hc).mul g)

theorem evolve (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hu : tick b j ≤ u) (h : u ≤ y) (hy : y ≤ tick b (j+1)) (ω : Space Ω) (mode : Bool) :
    (∫ x in u..y, slope b j mode x ω) = field b j mode y ω - field b j mode u ω := by
  have hc := (regular hr hj ω mode).mono (Icc_subset_Icc hu hy)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    ((continuous hr hj ω mode).mono (Icc_subset_Icc hu hy))
    (fun _ hx => derivative hr hj (Icc_subset_Icc hu hy (Ioo_subset_Icc_self hx)) ω mode)
    (hc.intervalIntegrable_of_Icc (μ := volume) h)

end Flux
end Critical.Shield.Alarm
