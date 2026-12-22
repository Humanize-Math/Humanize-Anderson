import Critical.TransitMomentRules
import Critical.TransitWideNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentSiteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
open Trajectory (direction LocalRay Rules stateBox)

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {f b n : ℕ} {R M c : ℝ} {v : State} {r : Rules}

def EarlyMean (s : Gauge W φ m B A) (w : Input) (v : State)
    (N R : ℝ) (f b : ℕ) : Prop :=
  ∀ L ∈ Icc A (2*N), ∀ p : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (crudePrice m) →
      p.Early h v f b

def EarlyHeat (s : Gauge W φ m B A) (w : Input) (v : State)
    (N R : ℝ) (f b : ℕ) : Prop :=
  ∀ p : s.Shot (-N/100), s.BeforeShot w (-N/100) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-N/100)) (crudePrice m) →
      p.Early h v f b

variable (ht : ReadControl W φ m B J R A f b)
  (hv : ‖direction v‖ ≤ Real.exp (8*A)) (hk : ‖kinetic v‖ ≤ A^2)

private theorem loss_price (hb : 0 < β) (hN : 0 < N) (hn : N ≤ A) (hr : c ≤ β/60) :
    Real.exp (-(β/30)*A)/2 ≤ Real.exp (-(2*c*N))/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr

  linarith only [mul_le_mul_of_nonneg_right hr hN.le,mul_le_mul_of_nonneg_left hn hb.le]

include ht hv hk in
theorem ReadControl.early_center (hN : 0 < N) (hr : c ≤ β/60)
    (hc : Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (he : s.EarlyHeat w v N R f b) : s.CenterVelocity w v N c := by
  have hp : w ∈ Plate β J A := by rw [ha];exact hs.2.plate hc.positive hN
  have h₀ : N ≤ A := (le_max_left _ _).trans_eq ha.symm
  have h₁ : -w.1 ≤ 2*N := hs.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
    (by fun_prop) continuousAt_const (fun h => h.top.trans h.short)
  have hy : -N/100 ≤ -β*(-w.1) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ q.beta.le,mul_le_mul_of_nonneg_right ht.beta hN.le,hN]
  have hy' := hy.trans (mul_le_mul_of_nonpos_left hp.1 (neg_nonpos.mpr q.beta.le))
  have hs' := before_heat (s:=s) ht.beta hN hc hs hn ha
  refine ⟨hv,?_⟩
  intro p h
  have hE := center_exclusion ht.beta hc hs hn ha hw h
  have hm := (ht.moment p h hp (by linarith only [h₀]) hy' hs' hw
    (h.before_cells hy) hE hv hk (he p hs' h hE)).2
  have hh := loss_price q.beta hN h₀ hr
  exact ⟨fun k hu => (hm.field k hu).trans hh,hm.mixed.trans hh⟩

include ht hv hk in
theorem ReadControl.early_views (hN : 0 < N) (hM : 0 < M) (h₀ : N ≤ A)
    (hr : r.c ≤ β/60) (hc : Covered W φ m B J R M)
    (hn : ⌊A⌋₊ = n) (ha : A = max M (n:ℝ))
    (he : NearSite W φ m B J R M n w → ∃ s : Gauge W φ m B A,
      (∀ᶠ u in 𝓝 w, s.Room u) ∧ s.EarlyMean w v M R f b) :
    ∀ᶠ u in 𝓝[stateBox n] w, ∀ {L T : ℝ} (g : Gauge W φ m B T),
      ⌊T⌋₊ = n → M ≤ T → T ≤ -u.1 → Site W φ m B J R M L n u →
      LocalRay (g.view (-β*L)) u (direction v) (cost r N) := by
  by_cases hs : NearSite W φ m B J R M n w
  · obtain ⟨s,hw,hmean⟩ := he hs
    have hMA : M ≤ A := (le_max_left _ _).trans_eq ha.symm
    have hpos : 0 < cost r N := mul_pos (by linarith only [r.size]) (Real.exp_pos _)
    have hne := s.uniform_ray (L := -2*β*M) (v := direction v) hw hpos
    have hp : w ∈ Plate β J A := by rw [ha];exact hs.plate hc.positive hM
    have hactive := SiteAlarms.near (ht.site s) hc hMA hn ha hw
    have hc' := hc.near (n := n) (w := w)
    rw [← ha] at hc'
    filter_upwards [hc' s hn hw,hne.filter_mono nhdsWithin_le_nhds,
      hactive.filter_mono nhdsWithin_le_nhds,
      (s.before_center hc hM hn ha hs).filter_mono nhdsWithin_le_nhds]
      with u hu' h' hact hb
    intro L T g hi hg hz hsite
    have hab : A ≤ T := ha.le.trans (max_le hg (hi ▸ Nat.floor_le g.pos.le))
    have hab' := hab.trans (hz.trans hsite.top)
    have hp' := s.meter_index hab' (by linarith only [hsite.short,hMA])
    have hq := g.meter_index (hz.trans hsite.top) (by linarith only [hsite.short,hg])
    let p : s.Shot (-β*L) := ⟨hp'.1,hp'.2⟩
    let z : g.Shot (-β*L) := ⟨hq.1,hq.2⟩
    have hy : -2*β*M ≤ -β*L :=
      by linarith only [mul_le_mul_of_nonneg_left hsite.short q.beta.le]
    have hy' : -A/100 ≤ -β*L := by
      linarith only [hy,mul_le_mul_of_nonneg_right ht.beta hM.le,hMA,hM]
    have ht' := mul_le_mul_of_nonpos_left hab' (neg_nonpos.mpr q.beta.le)
    rw [← s.same_view g (hn.trans hi.symm) p z]
    refine h' _ ⟨hy,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
      (s.pos.le.trans hab')⟩ p (ht.ray p hw hp.1 ⟨hv,?_⟩)
    intro h
    have hf := hu' L hsite p h
    have hL : h.LateCells (s.grid.firstFace (-β*L)) (Real.exp ((12/5)*(-β*L))) :=
      fun l hl _ => hact L hsite p h l hl
    have hr' := (ht.moment p h hp hy' ht' (hb L hsite) hw hL hf hv hk
      (hmean L ⟨hab',hsite.short⟩ p (hb L hsite) h hf)).1
    refine ⟨hf,hr'.trans ?_⟩
    have hh := loss_price q.beta hN h₀ hr
    have hh' : Real.exp (-(2*r.c*N)) ≤ Real.exp (-r.c*N) :=
      Real.exp_le_exp.mpr (by linarith only [mul_pos r.rate hN])
    unfold cost
    linarith only [hh,hh',Real.exp_pos (-r.c*N),
      mul_le_mul_of_nonneg_right r.size (Real.exp_pos (-r.c*N)).le]
  filter_upwards [not_frequently.mp hs] with u hu'
  intro L A g _ _ _ h
  exact (hu' ⟨L,h⟩).elim

end Gauge
end Critical.Shield.Method.Vary
