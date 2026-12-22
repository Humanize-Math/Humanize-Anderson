import Critical.TransitBorderCharge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


variable (g : Gauge W φ m B A)

/-- Along the one-sided approach to an integral face the normalized
clock is fixed; the length in the deviation price still varies. -/
theorem price_moving (hd : D ⊆ Slice β J A M x) :
    ContinuousOn (fun l =>
      let a := g.rolling l (approach x M l)
      Seed.deviation a.i a.x a.τ (a.r.t (j+1))) D := by
  let X := 2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det/M - 1
  let H := Real.log (Real.sqrt (g.grid.t (j+1)) / Real.sqrt g.startTime)
  let F (l : ℝ) := Real.exp (-(8/3)*(49/50)*l*(1+X-H/l))
  have hl (l) (h : l ∈ D) := g.pos.trans_le (hd h).1.1
  have hc : ContinuousOn F D := by
    have hh : ContinuousOn (fun l => H/l) D :=
      continuousOn_const.div continuousOn_id (fun _ h => (hl _ h).ne')
    exact (continuousOn_const.mul continuousOn_id |>.mul (continuousOn_const.sub hh)).rexp
  refine hc.congr ?_
  intro l h
  have ha := (hd h).1.1
  have hb := (hd h).2
  have hm := (hl l h).trans_le (hd h).1.2
  let y := approach x M l
  have hs : y.2.1 * Real.sqrt l = x.2.1 * Real.sqrt M :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hl _ h)).ne'
  have he : y.2.1^2 * l = x.2.1^2 * M := by
    have hh := congrArg (fun r : ℝ => r^2) hs
    dsimp only at hh
    rwa [mul_pow,mul_pow,Real.sq_sqrt (hl _ h).le,Real.sq_sqrt hm.le] at hh
  have hx : (g.fixedCourse (hl l h) y).x = X := by
    let p := record (hl l h) y
    change p.i.y*Real.sqrt p.G.det/p.i.length - 1 = _
    rw [show p = record (hl l h) y from rfl,clock_eq _ _ hb.toInside,
      (values _ _ hb.toInside).2.2,record_length]
    change 2*Real.pi^2/y.2.1^2*Real.sqrt (G x).det/l - 1 = _
    rw [div_mul_eq_mul_div,div_div,he,← div_div,← div_mul_eq_mul_div]
  dsimp only
  rw [← g.fixed_rolling ha,Seed.deviation,hx,Seed.elapsed]
  change Real.exp (-(8/3)*(49/50)*(record (hl l h) y).i.length*
    (1+X-H/(record (hl l h) y).i.length)) = _
  rw [record_length]

theorem charge_limit {f : ℝ → Trajectory.Body} {l : ℕ → ℝ}
    (hf : ContinuousOn f D)
    (hl : ∀ t ∈ D, A ≤ t) (hu : ∀ t ∈ D, t ≤ (⌊A⌋₊:ℝ)+1)
    (hs : ∀ t ∈ D, Trajectory.Body.Safe β J t (f t))
    (hd : D.Countable) (hj : j < g.grid.k)
    (hb : ContinuousOn (fun t =>
      let a := g.rolling t (f t)
      Seed.deviation a.i a.x a.τ (a.r.t (j+1))) D)
    (hm : M ∈ D) (ht : Tendsto l atTop (𝓝[D] M))
    (he : ∀ n, Charge W (g.rolling (l n) (f (l n))) ⌊A⌋₊ j) :
    Charge W (g.rolling M (f M)) ⌊A⌋₊ j := by
  let c t := g.rolling t (f t)
  let p := g.path id f hf hl hs
  have hp (t) (_ : t ∈ D) : ((c t).pre j).ref.D = (p.ref t).D := by
    let d := g.baseAt t (f t)
    have hh := (m.rule W g.grid (c t).a ⌊A⌋₊).principal g.grid g.rolling_good.2.1.1 d j
    exact congrArg Modes.Kinetic.D hh
  refine Checks.lim (H := fun n => (sheet W (c (l n)) ⌊A⌋₊ j).m)
    ((hb M hm).tendsto.comp ht) ?_ he
  filter_upwards [g.rolling_phases id f continuousOn_id hf hl hu hs hd hj.le] with z hz
  have hg (t) (h : t ∈ D) := g.rolling_lower (hs t h) (hl t h) (hu t h) hj.le z _
    (g.grid.step j hj).1 (g.grid.drift j hj).2
  exact ((p.amplitude W m g.grid ⌊A⌋₊ j (b := fun t => (c t).pre j)
    z hp hz hg) M hm).tendsto.comp ht

end Border
end Critical.Shield.Method.Vary
