import Critical.ChartTests

/-!
# Local data for the physical readout of §14

The initial part of the insertion path is compared at positive scalar
damping. At the observation radius it is joined to the two damped grids.
The same physical layers are used for the site estimates on the prefix
and the quadratic cell estimates on the rest of the path. All numerical
constants needed for the spectral band and the meter are chosen here.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Modes Finset
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

namespace Readout
open Trajectory.Chart

/-- Fixed data for the two radii and the cost per insertion. The
auxiliary and spectral constants are allowed to depend on this plan. -/
structure LocalPlan (c : ℝ) where
  s : Schedule c
  upper : s.b ≤ 1
  stopping : 8*s.β < Critical.Budget.tau s.b/2
  damping : 40*s.ι < (s.β/10)/4
  order : 8*s.β < ((s.n:ℝ)-1)*s.ι
  loss : Loss
  δ : ℝ
  gap : 0 < δ
  C : ℝ
  large : 160000 ≤ C
  power : ℝ

namespace LocalPlan
variable {c : ℝ} (d : LocalPlan c)

/-- These time and step restrictions are available for the radii of
the comparison argument, before imposing any local estimates. -/
theorem of_scales {κ t : ℝ} (p : Critical.Budget.Scales c κ t)
    (l : Loss) {δ : ℝ} (hd : 0 < δ) {C : ℝ} (hC : 160000 ≤ C) (power : ℝ) :
    ∃ d : LocalPlan c, d.s.b = p.b ∧ d.s.β = p.β ∧ d.loss = l ∧
      d.δ = δ ∧ d.C = C ∧ d.power = power := by
  obtain ⟨s,r,hb,hβ,_,hx⟩ := Choice.choose p (le_refl 1)
  have hu := (lt_min_iff.mp (lt_min_iff.mp p.intermediate.2).2).2
  unfold Critical.Budget.a at hu
  have ht : 8*s.β < Critical.Budget.tau s.b/2 := by
    rw [hb,hβ]
    linarith only [p.stopping.1,p.stopping.2.1]
  exact ⟨⟨s,by linarith only [hu,hb],ht,hx.damping,hx.order,l,δ,hd,C,hC,power⟩,
    hb,hβ,rfl,rfl,rfl,rfl⟩

def t := Critical.Budget.tau d.s.b

theorem positive : 0 < d.s.β := d.s.positive.trans d.s.damping

theorem time_pos : 0 < d.t := by
  unfold t Critical.Budget.tau
  exact div_pos (d.positive.trans d.s.intermediate) (by norm_num)

/-- A single band is enough. Its terminal radius is the cap of the
readout and its tail exponent is exactly half the comparison time. -/
def limits : BandLimits d.t where
  C := d.C
  β := d.s.β
  D := max (4 + 3*d.C*Real.exp 2 + d.C) (3*d.C+2*Wegner.constant*d.C)
  a := d.t/2
  large := d.large
  positive := d.positive
  tail := half_pos d.time_pos
  exponent := by unfold t Critical.Budget.tau; linarith only [d.upper]
  room := by unfold t; linarith only [d.positive,d.stopping]
  bound := ⟨le_max_left _ _,le_max_right _ _⟩

theorem D_large : 4 ≤ d.limits.D := by
  have hc : 0 ≤ d.limits.C := by linarith only [d.limits.large]
  have he := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc) (Real.exp_pos 2).le
  linarith only [d.limits.bound.1,hc,he]

def rates : Rates d.s.budget where
  B := max (3*d.limits.D) (2/(10*d.δ)*(1+gapCost (10*d.δ)))
  t := d.t
  η := d.s.β/40
  nonneg := le_max_of_le_left (by linarith only [d.D_large])
  lift := div_pos d.positive (by norm_num)
  returnMargin := d.stopping
  order := by
    change 2*d.s.β < ((d.s.n:ℝ)-1)*d.s.ι
    linarith only [d.positive,d.order]

theorem budget : 3*d.limits.D ≤ d.rates.B := le_max_left _ _

theorem size : 11 ≤ d.rates.B := by linarith only [d.D_large,d.budget]

theorem choice : Choice d.s d.rates := by
  refine ⟨rfl,d.damping,d.order,?_⟩
  change d.s.β/40 + 10*d.s.ι < d.s.β/10
  linarith only [d.positive,d.damping]

def activity : Activation d.rates where
  C := max d.loss.K d.C
  p := d.power
  K := 4*d.s.β + d.rates.η + 1
  nonneg := d.loss.pos.le.trans (le_max_left _ _)
  lower := by linarith only [d.size]
  margin := d.choice.lift
  exception := lt_add_one _

theorem allowance {δ : ℝ} (hδ : d.δ ≤ δ) :
    2/(10*δ)*(1+gapCost (10*δ)) ≤ d.rates.B := by
  have h₀ : 0 < 10*d.δ := mul_pos (by norm_num) d.gap
  have h₁ := mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 10)
  have h₂ : gapCost (10*δ) ≤ gapCost (10*d.δ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) h₀ h₁)
  exact (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) h₀ h₁)
    (add_le_add le_rfl h₂) (add_nonneg zero_le_one (gapCost_pos _).le)
    (div_nonneg (by norm_num) h₀.le)).trans (le_max_right _ _)

def sigma (j : ℕ) := Real.exp (-5*(d.t*scale j))

def Ready (j : ℕ) : Prop :=
  d.loss.amount (d.sigma j) d.s.b (scale j) (d.C*Real.exp (4*d.s.β*scale j)) ≤
    d.limits.D*Real.exp (-7*(d.t*scale j)/2)

/-- The prefix stops at b, not at β. This permits charging both inverse
damping factors and retaining the rate 7t/2 in the return to the real axis. -/
theorem eventually_ready : ∀ᶠ j in atTop, d.Ready j := by
  have ht : 2*(5*d.t) + 4*d.s.β + 7*d.t/2 < d.s.b/10 := by
    have hh := d.stopping
    unfold t Critical.Budget.tau at *
    linarith only [d.positive,hh]
  have hb : 7*d.t/2 < 1 := by unfold t Critical.Budget.tau; linarith only [d.upper]
  have h := d.loss.eventual_amount (C := d.C) ht hb
  filter_upwards [scale_tendsto.eventually h] with j hj
  rw [show -(5*d.t)*scale j = -5*(d.t*scale j) by ring,
    show -(7*d.t/2)*scale j = -7*(d.t*scale j)/2 by ring] at hj
  exact hj.trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (by linarith only [d.D_large]))

end LocalPlan

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c L : ℝ} {i : ℕ}

/-- Only local hypotheses are imposed on the physical layers. The
terminal reading is the actual undamped entry at the cap. -/
structure LocalReading (d : LocalPlan c) (p : Record.Point (scale i) L)
    (x : p.Layers φ W d.C d.s.β) (record : ℝ) where
  m : ℕ
  stop : m ≤ x.k
  gap : d.δ ≤ x.δ
  matrix : matrixCube p.G ((10*d.δ)/256)
  count : x.loss.K ≤ d.loss.K
  evolution : ∀ ω, ∃ h : Run x.layer ω x.k x.D x.δ x.B,
    h.a = reference p ∧
    (h.t m ≤ (d.s.r i)^2 ∧ (d.s.r i)^2 ≤ (1+10*x.δ/2)*h.t m) ∧
    (h.t x.k ≤ (d.s.d i)^2 ∧ (d.s.d i)^2 ≤ (1+10*x.δ/2)*h.t x.k)
  sites : ∀ l < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
    d.loss.Local (d.sigma i) d.s.b (scale i) (x.layer l).t
      (traceMean (normalProduct P : Measure (Ω × ℝ))
        (((x.layer l).layer (normalProduct P : Measure (Ω × ℝ))).level.Y (scale i)))
      (siteMean (normalProduct P : Measure (Ω × ℝ)) (x.inverse (d.sigma i) l)) t
  value : record = -((d.s.β*scale i)^(1/4:ℝ))*(((d.s.data i).K⁻¹)^2 *
    ((∫ ω, observation d.s i (x.layer x.k).start.A 0 0 ω
      ∂(normalProduct P : Measure (Ω × ℝ))) - (d.s.data i).K))
  cells : ∀ j ∈ range d.s.n, ∀ k ∈ range d.s.n,
    ∀ l, m ≤ l → l < x.k → ∃ q : ActiveRadius d.s.β (scale i),
    ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (MaskedCell d.activity i q
      (maskedMean d.s i (normalProduct P) x l (j+1) (k+1)) t)

namespace LocalReading
variable {d : LocalPlan c} {p : Record.Point (scale i) L}
  {x : p.Layers φ W d.C d.s.β} {record : ℝ}

def run (h : LocalReading d p x record) (hr : d.Ready i) :
    x.Prefix (d.sigma i) h.m (d.limits.D*Real.exp (-7*(d.t*scale i)/2)) where
  pos := Real.exp_pos _
  stop := h.stop
  v := d.s.b
  hv := d.positive.trans d.s.intermediate
  join l hl ω := (h.evolution ω).choose.join l (hl.trans_le h.stop)
  loss := d.loss
  count := (Nat.cast_le.mpr h.stop).trans (x.count.trans
    (mul_le_mul_of_nonneg_right h.count (scale_pos i).le))
  small := hr
  sites := h.sites

end LocalReading
end Readout

namespace Trajectory.Chart
open Readout
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

/-- The layer data are independent of proofs of the eventual numerical
thresholds used in forming the spectral band. -/
def LocalMeasurements : Prop :=
  ∃ d : LocalPlan (q.rate/2),
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 m) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
      ∃ layers : (q.point j z).Layers φ W d.C d.s.β,
        Nonempty (LocalReading d (q.point j z) layers (z.reading (q.M j)))

variable {q φ W u}

theorem LocalMeasurements.measurements (h : q.LocalMeasurements φ W u) :
    q.Measurements φ W u := by
  obtain ⟨d,hh⟩ := h
  refine ⟨d.s,d.rates,d.activity,d.limits,d.choice,?_⟩
  intro i a m hi ha
  filter_upwards [hh i a m hi ha,d.eventually_ready] with j hn hr
  filter_upwards [hn] with n hz
  let z := q.testPoint (i n) (a n) j
  obtain ⟨layers,⟨l⟩⟩ := hz
  refine ⟨layers,?_⟩
  intro hp
  let y : Meter d.rates j (q.band φ W d.limits j z layers hp) := {
    m := l.m
    rate := le_rfl
    budget := d.budget
    size := d.size
    distance := l.run hr
    allowance := d.allowance l.gap
    matrix := fun m n => (l.matrix m n).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l.gap (by norm_num)) (by norm_num))
    evolution := l.evolution }
  exact ⟨y,l.value,l.count.trans (le_max_left _ _),l.cells⟩

end Trajectory.Chart
end Critical
