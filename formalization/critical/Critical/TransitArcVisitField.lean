import Critical.TransitArcVisitReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {g : Gauge W φ m B A}

/-- A bound at the limiting center, before change of velocity or convexification. -/
def VisitField (g : Gauge W φ m B A) (h : g.Room w) (V : ℝ) (e : State) : Prop :=
  ∀ {y : ℝ} (p : g.Shot y), -Critical.Budget.a*A ≤ y → y ≤ -d.s.β*A →
    g.BeforeShot w y (2*V) → h.Exclusion (g.grid.firstFace y) (crudePrice m) →
    h.LateCells (g.grid.firstFace y) (Real.exp ((12/5)*y)) →
    p.FixedLocal h (direction e) (Shot.Rate (direction e) A (Real.exp (-A/9)) y)

theorem VisitReady.allowed (hr : VisitReady W φ m B J V γ κ M C c)
    (hc : Covered W φ m B J V M) (hs : ActiveCenter W φ m B J V M n w)
    (he : ⌊A⌋₊ = n) (ha : A = max M (n:ℝ)) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    {e : State} (hv : ‖direction e‖ ≤ Real.exp (8*A)) (hkin : ‖kinetic e‖ ≤ A^2)
    (hf : VisitField g hw.self_of_nhds V e) :
    ∀ᶠ u in 𝓝[Trajectory.stateBox n] w, e ∈ HarmonicAllowed W φ m B J V γ M κ n u := by
  let h := hw.self_of_nhds
  have hm : 0 < M := by linarith only [hr.size]
  have hM : M ≤ A := (le_max_left _ _).trans ha.ge
  have hn : (n:ℝ) ≤ A := (le_max_right _ _).trans ha.ge
  have hA : A ≤ (n:ℝ)+1 := by rw [← he]; exact (Nat.lt_floor_add_one _).le
  have hW : A ≤ -w.1 := ha.le.trans hs.2.bottom
  have hW' : -w.1 ≤ (n:ℝ)+1 := by
    refine hs.2.limit (f:=fun u => -u.1) (g:=fun _ => (n:ℝ)+1) (by fun_prop)
      continuousAt_const ?_
    intro u L hx
    change -u.1 ≤ (n:ℝ)+1
    linarith only [hx.range.1.1]
  have hb : d.s.β ≤ 1/2 := by linarith only [hr.early,hr.small]
  have ht : ‖direction e‖ ≤ Real.exp (10*(n:ℝ)) :=
    hv.trans (Real.exp_le_exp.mpr (by linarith only [hA,hr.size,hM]))
  obtain ⟨g'⟩ := (hr.middle (n:ℝ) (by linarith only [hA,hM])).1
  have b₀ := (hr.surface A hM g).1
  have ht₀ := VisitProbe.stable hw b₀ g' hb (by rw [Nat.floor_natCast,he])
    (by linarith only [hr.price,hM,hA]) hn hA ht
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ht₀,visit_at_center hc hm hs he ha hw h]
    with u hstable hu N L a b hit hi z hz bz hy hy'
  refine ⟨ht,?_⟩
  have hN : M/4 ≤ N := by linarith only [hit.top,hit.high]
  have hN' : 6 ≤ N := by linarith only [hN,hr.size]
  have h₀ : 0 ≤ N := by linarith only [hN']
  have hl := (hit.scale_range hN').1
  obtain ⟨h₁,_,h₂⟩ := hit.open_range hi
  rw [← ha] at h₁
  have hL : A ≤ 4*N := (h₁.le.trans h₂.le).trans hit.high
  obtain ⟨⟨f⟩,⟨f'⟩⟩ := hr.middle (-u.1) (by linarith only [h₁,hM])
  have hs' := hit.site hi (zero_le_one.trans hr.large) (by linarith only [hb]) f f'
  have hyL : -γ*N ≤ -d.s.β*L := by
    linarith only [mul_le_mul_of_nonneg_right hr.early h₀,
      mul_le_mul_of_nonneg_left hit.high s.beta.le,mul_nonneg s.beta.le h₀]
  obtain ⟨hbefore,hex⟩ := hu hs' hyL
  have hly : -γ*N < -d.s.β*A := by
    linarith only [hyL,mul_lt_mul_of_pos_left (h₁.trans h₂) s.beta]
  have hly' : -γ*N ≤ -d.s.β*(-w.1) := by
    have hu' : -w.1 ≤ 8*N := by linarith only [hW',hn,hL,hN']
    linarith only [mul_le_mul_of_nonneg_right hr.early h₀,mul_le_mul_of_nonneg_left hu' s.beta.le]
  have hly'' : -Critical.Budget.a*A ≤ -γ*N := by
    unfold Critical.Budget.a
    linarith only [hl,hn,mul_le_mul_of_nonneg_right hr.small h₀,h₀]
  have p := g.strip_shot ((neg_le_neg hn).trans hy) hly.le
  have hs₀ := hr.center _ hM hW p h hex
  have hfix := hf p hly'' hly.le hbefore hex (h.before_cells hly')
  obtain ⟨a',hd,hd'⟩ := hr.estimate N hN p h hw hW (hl.trans hn) hL hl b₀ hy' hv hkin hs₀ hfix
  rw [← Shot.visit_time] at hy'
  exact hstable.transfer p z.shot hz hy (hly.trans_le
    (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr s.beta.le))) hy' bz hs₀
    (hr.target N hN hit hi z hz.self_of_nhds) hd hd'


end Batch
end Critical.Shield.Method.Vary
