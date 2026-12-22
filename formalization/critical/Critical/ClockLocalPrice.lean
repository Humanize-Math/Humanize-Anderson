import Critical.ClockDiagonalRestore
import Critical.TransitTangentLarge

/-! Explicit bounds at the first scan. Both resolvents use the same moving screen. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance local_diagonalPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



/-- Only the observation time and the cost of the ambient mesh enter
the estimate for the differentiated modes. The damping scale may differ. -/
structure ModeScale (g : Gauge W φ m B A) (X N : ℝ) : Prop where
  account : g.Account X
  big : 1000000 ≤ X
  spread : q.setup.potential/g.startTime ≤ X^2
  screen : RealAxis.HeatSymbol.time (-(-Critical.Budget.a*N)) ≤ β

theorem Large.modeScale {X Z : ℝ} (h : g.Large X Z) : g.ModeScale X Z :=
  ⟨h.account,h.big,h.spread,h.screen⟩

theorem Large.later {X Z : ℝ} (h : g.Large X Z) (hs : radiusTime (-N/100) ≤ β) :
    g.ModeScale X N := by
  refine ⟨h.account,h.big,h.spread,?_⟩
  rw [RealAxis.HeatSymbol.time,neg_neg,show -Critical.Budget.a*N = -N/100 by
    unfold Critical.Budget.a;ring]
  exact hs

namespace Shot
variable {X : ℝ} (p : g.Shot (-N/100)) (h : g.Room w) (b : g.ModeScale X N)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)


private theorem low_frequency {k : Grid 4} (hk : lowProbe k) : massiveFrequency 1 k ≤ 129 := by
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]

include b in
theorem scaled_time_small : t₀/β ≤ 1 := by
  rw [div_le_one q.beta]
  have hs := b.screen
  rw [RealAxis.HeatSymbol.time,neg_neg,show -Critical.Budget.a*N = -N/100 by
    unfold Critical.Budget.a;ring] at hs
  exact hs

include b in
theorem scaled_ref_bound (ha : N ≤ A) {k : Grid 4} (hk : lowProbe k)
    {x : Coordinates.Kinetic} (hx : ‖x‖ ≤ 1/8) : |refSum t₀ x k| ≤ X^2 := by
  have ht := Mass.pos (-N/100)
  have he : t₀⁻¹ ≤ X := by
    rw [b.account.ambient,radiusTime,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    linarith only [ha,g.pos]
  have h₁ : refSymbol x k ≤ 3/2*massiveFrequency 1 k := (cube (0,0,x) hx).upper k
  have h₂ : refShift t₀ x k ≤ X := (correctionSymbol_le_inv_time ht (refSymbol_pos hx k)).trans he
  rw [abs_of_pos (refSum_pos ht hx k),refSum]
  nlinarith only [h₁,h₂,low_frequency hk,b.big]

private theorem resolver_factor (hx : 256 ≤ X) :
    2*(8*(1+X^2*2)+2) ≤ X^3 := by
  have hX : 1 ≤ X := by linarith only [hx]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg X),one_le_pow₀ hX (n:=2)]

include b in
theorem scaled_transformed (f : g.Room u') {x : Coordinates.Kinetic}
    (hx : x = kinetic u'.2.1)
    (hs : Secure (c₀).b t₀ x (2*(t₀/β))) (z : ℕ → Ω) :
    ‖reaction (f.contact p.bound p.arc).b t₀ x z - reaction (c₀).b t₀ x z‖ ≤
      X^3 * (Real.exp (historyExponent m*A) * charge X f h z) := by
  subst x
  let d := f.contact p.bound p.arc
  let T := Real.exp (historyExponent m*A) * charge X f h z
  have hc := covers_dist b.account f h z
  have he : charge X f h z ≤ T := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) g.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans he
  let j := g.grid.firstFace (-N/100)
  have h₁ (i k) := (f.matrix_dist h i k).trans (hc.trans he)
  have h₂ : ‖d.b.V z - (c₀).b.V z‖ ≤ T :=
    history_exp f h z p.bound (covers_matrix b.account f h z) (covers_field b.account f h z)
  have hu : ‖(c₀).b.V z‖ ≤ X^2 := (h.bounded p.bound _).trans b.spread
  obtain ⟨hr,hR⟩ := (p.mode_frame f).1.solve z
  obtain ⟨hq,hQ⟩ := hs.solve z
  rw [p.mode_screen f] at hr hq
  have hL : t₀/β ≤ 1 := scaled_time_small b
  have hv := VaryMatrix.inverse_compare (d:=d.b) (e:=(c₀).b) (z:=z)
    (a:=d.a) (b:=d.a) (s:=d.s)
    f.cube h.cube (f.kinetic_stage j) (h.kinetic_stage j)
    h₀ h₁ h₂ hu (.inl rfl) hr hq (hR.trans (hL.trans one_le_two))
    (hQ.trans (by linarith only [hL]))
  exact hv.trans (mul_le_mul_of_nonneg_right (resolver_factor b.account.large) h₀)

end Shot
end Gauge
end Critical.Shield.Method.Vary
