import Critical.TransitPairCorrection

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitPairRefineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}





def Refinable (J A R : ℝ) (j : ℕ) : Prop :=
  ∀ y : Record.Point (scale (j+1)) q.L,
    q.ShortClock y → q.Started φ W d B s m R y j →
      |y.c|+1 ≤ q.L*Real.exp (2*scale (j+1)) ∧
      ∀ l, j ≤ l → l ≤ j+1 →
        q.SafeMasses φ W d B s m J A y l {c | |c-y.c| ≤ Real.sqrt (d.s.β/2)}

theorem refinable [StandardBorelSpace Ω] [Nonempty Ω]
    (data : Tilt.Data W φ m q.L B J A rates e (|m.badRate|+12))
    (hL : 2 ≤ q.L) (hj : 1 ≤ J) (hr : 0 < R)
    (hJ : Half.threshold φ q.L B R < J-1) (ha : 4*R < A)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) :
    ∀ᶠ j in atTop, q.Refinable φ W d B s m J A R j := by
  filter_upwards [q.started_segment φ W d B s m data hL hj hr hJ ha hs] with j h p hc hp
  obtain ⟨hb,hs⟩ := h p (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) hc hp
  exact ⟨hb,fun l hl hl' => hs l hl (scale_mono hl') _ fun _ h => h⟩

variable {q φ W d B s m} {j : ℕ}

theorem Refinable.adjust (h : q.Refinable φ W d B s m J A R j)
    (hseg : q.EndSegments φ W d B s m J A j) (hj : 1 ≤ scale j) (hη : 0 < q.η)
    {p z : Record.Box} (hne : ¬q.Same (j+1) p z)
    (hc : q.ShortClock (q.point (j+1) z))
    {a : ℝ} (ha : |a| ≤ q.L*Real.exp (2*scale (j+1)))
    (hs : q.Started φ W d B s m R {q.point (j+1) z with c := a, mass := ha} j)
    (hint : ∀ l, j ≤ l → q.SafeMasses φ W d B s m J A (q.point (j+1) z) l
      (uIoo a (q.point (j+1) z).c))
    (hf : |q.alongMean φ W d B s m (j+1) z a - q.localMean φ W d B s m (j+1) p| ≤
      correctionSize d.s.β (Real.exp (-(8*(2*q.massRate))*scale j))/2)
    (hg : let w := q.point (j+1) p
      let y := q.point (j+1) z
      let G := q.physicalMean φ W d B s m (q.radialChoice d B s) j
      |G w.i w.G w.c - G y.i y.G a| ≤ Real.exp (-(8*(2*q.massRate))*scale j)/4) :
    q.PairAdjustment φ W d B s m J A j p z := by
  let w := q.point (j+1) p
  let y := q.point (j+1) z
  let y' : Record.Point (scale (j+1)) q.L := { y with c := a, mass := ha }
  let F := q.alongMean φ W d B s m (j+1) z
  let G := q.physicalMean φ W d B s m (q.radialChoice d B s) j
  let α := 1/4*scale j^(-q.η)
  have hn := scale_pos (j+1)
  have hl := scale_mono (Nat.le_succ j)
  have ht : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have hα : α ≤ 1/2 := by
    dsimp only [α]
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr hη.le)]
  obtain ⟨hd,hnear⟩ := h y' hc hs
  have safe {x : ℝ} (hx : |x-a| ≤ Real.sqrt (d.s.β/2)) (l : ℕ) (hl : j ≤ l) (hl' : l ≤ j+1) :
      q.SafeMasses φ W d B s m J A y' l (uIoo x a) := by
    have hu (t : ℝ) (h : t ∈ uIoo x a) : |t-a| ≤ Real.sqrt (d.s.β/2) := by
      obtain ⟨h₁,h₂⟩ := within_radius hx h
      exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
    exact ⟨fun t h => (hnear l hl hl').1 t (hu t h),fun t h => (hnear l hl hl').2 t (hu t h)⟩
  have hder (x : ℝ) (hx : |x-a| ≤ Real.sqrt (d.s.β/2))
      (hb : |x| ≤ q.L*Real.exp (2*scale (j+1))) :
      MassSlope F (d.s.β*scale (j+1)) (scale (j+1)) α x a ∧
      MassSlope (G y.i y.G) (d.s.β*scale j) (scale (j+1)) α x a :=
    ⟨hseg (j+1) (Nat.le_succ _) y' le_rfl (by linarith only [hn]) x hb hc
      (safe hx _ (Nat.le_succ _) le_rfl),
      hseg j le_rfl y' hl ht x hb hc (safe hx _ le_rfl (Nat.le_succ _))⟩
  obtain ⟨x,hx,hb,he,hg'⟩ := Match.correct (G:=G y.i y.G) (Y:=G w.i w.G w.c)
    s.beta s.short (scale_pos j) hn ht hα (Real.exp_pos _) hd hf hg hder
  exact ⟨x,hb,fun h => (hne h).elim,he,
    (hint _ (Nat.le_succ j)).join (hnear _ (Nat.le_succ j) le_rfl) hx,
    (hint _ le_rfl).join (hnear _ le_rfl (Nat.le_succ j)) hx,hg'⟩

end Critical.Trajectory.Chart
