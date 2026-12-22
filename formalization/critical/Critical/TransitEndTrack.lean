import Critical.TransitEndLaw
import Critical.FixedTrackNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndTrackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



open Critical.Budget

private theorem end_reserve (hN : 100 ≤ N) (hn : N ≤ A) (hz : N ∈ Icc Z (2*Z))
    (hC : 1 ≤ C) (hα : 10*α ≤ tau Critical.Budget.a) :
    9*Real.exp (-A) ≤ (C/4)*Real.exp (-5*α*Z) := by
  have hZ : 0 ≤ Z := by linarith only [hN,hz.2]
  have h : 36 ≤ Real.exp (-5*α*Z- -A) := by
    unfold tau Critical.Budget.a at hα
    linarith only [hN,hn,hz.1,mul_le_mul_of_nonneg_right hα hZ,Real.add_one_le_exp (-5*α*Z- -A)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h,mul_le_mul_of_nonneg_right hC (Real.exp_pos (-5*α*Z)).le]


theorem end_exclusion (hb : β ≤ 1/100000000) (hn : 0 < N)
    (hc : Covered W φ m B J R N) {n : ℕ} (hs : ActiveCenter W φ m B J R N n w)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (h : s.Room w)
    (p : s.Shot (-Critical.Budget.a*N)) :
    h.Exclusion (s.grid.firstFace (-Critical.Budget.a*A)) (crudePrice m) := by
  have hh := still_exclusion hb (show N ∈ Icc N (2*N) from ⟨le_rfl,by linarith⟩)
    hc hs he ha hw h
  have h₀ : -Critical.Budget.a*A ≤ -Critical.Budget.a*N :=
    mul_le_mul_of_nonpos_left ((le_max_left _ _).trans ha.ge) (by norm_num [Critical.Budget.a])
  exact fun l hlt i => hh l (hlt.trans_le (s.grid.first_le (h₀.trans p.arc.2))) i

/-- All terminal observations in a slot use the same test time. Other
slots use their own times and are compared after returning to the law. -/
theorem end_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A C α : ℝ} {w : Input} {s : Gauge W φ m B A} {d : State},
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, s.Room u) → 1 ≤ C → 10*α ≤ tau Critical.Budget.a →
        ‖direction d‖ ≤ Real.exp (8*A) →
        (∀ (p : s.Shot (-Critical.Budget.a*A)) (h : s.Room w),
            (ν₀).real (h.safe (s.grid.firstFace (-Critical.Budget.a*A)))ᶜ ≤
              Real.exp (-(crudePrice m+2)*A) →
            ∀ f, Controlled A f → |p.signedStill h (direction d) f| ≤
              C/4 * Real.exp (-5*max α 0*A)) →
        ∀ᶠ u in 𝓝[stateBox n] w, EndDirections W φ m B J R N C α n u d := by
  obtain ⟨U,hlarge⟩ := eventually_atTop.mp (large_tests W φ m B hb)
  filter_upwards [rooms W φ m B J R,still_safe W φ m J R hb hc,
    eventually_ge_atTop (2*U),eventually_ge_atTop (100:ℝ)] with N hroom hsafe hU hN hh
  intro n A C α w s d h₀ he ha hw hC hα hv hp
  subst A
  let A := max N (n:ℝ)
  have hn : N ≤ A := le_max_left _ _
  have hm : A ≤ 2*N :=
    h₀.2.bottom.trans (h₀.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun h => h.top.trans h.short))
  have hz : A ∈ Icc A (2*A) := ⟨le_rfl,by linarith only [hn,hN]⟩
  have hhalf : N ∈ Icc (N/2) (2*(N/2)) := by constructor <;> linarith
  have hh₀ := hlarge (N/2) (by linarith only [hU]) A
    ⟨by linarith only [hn,hN],by linarith only [hm]⟩
  have hr {u : Input} {g : Gauge W φ m B A} (hsite : ActiveCenter W φ m B J R N n u)
      (hwu : ∀ᶠ u in 𝓝 u, g.Room u) (h : g.Room u) {Z : ℝ} (hz : A ∈ Icc Z (2*Z)) :
      (ν₀).real (h.safe (g.grid.firstFace (-Critical.Budget.a*Z)))ᶜ ≤
          Real.exp (-(crudePrice m+2)*A) := by
    obtain ⟨hk,hy⟩ := g.test_index (hh₀ g).charges
    let p : g.Shot (-Critical.Budget.a*(N/2)) := ⟨hk,hy⟩
    have hu : -Critical.Budget.a*Z ≤ -Critical.Budget.a*(N/2) := by
      unfold Critical.Budget.a
      linarith only [hn,hz.2]
    refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans
      (hsafe hh hsite he rfl hwu hhalf p h)
    intro z hz h'
    apply hz
    rcases h' with h'|h'
    · exact Or.inl h'
    obtain ⟨l,hl,hh⟩ := Set.mem_iUnion₂.mp h'
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr
      ((Finset.mem_range.mp hl).trans_le (g.grid.first_le (hu.trans hy.2))),hh⟩)
  have hs := ProbeAt.together (N:=A) hw (direction d)
    (fun k => hr h₀ hw hw.self_of_nhds k.window)
  have hl := hlarge A (by linarith only [hU,hn,hN]) A ⟨le_rfl,by linarith only [hn,hN]⟩
  obtain ⟨hk,hy⟩ := s.test_index (hl s).charges
  let p : s.Shot (-Critical.Budget.a*A) := ⟨hk,hy⟩
  have h := hw.self_of_nhds
  have hb₁ := hr h₀ hw h hz
  have ha : 10*max α 0 ≤ tau Critical.Budget.a := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    exact max_le hα (by norm_num [tau,Critical.Budget.a])
  filter_upwards [hs.compare.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hw).filter_mono nhdsWithin_le_nhds] with u hu hwu
  intro L _ h₂ hsite g f hf
  let k : s.ProbeAt A := ⟨A,hz,p,f,hf⟩
  have hA := max_le hsite.bottom (show (n:ℝ) ≤ -u.1 by linarith only [hsite.range.1.2])
  have hw' := hroom g he hn u hA hsite
  have h₀' : ActiveCenter W φ m B J R N n u :=
    ⟨h₂,fun h => h.self_of_nhdsWithin hsite.range ⟨L,hsite⟩⟩
  obtain ⟨hk',hy'⟩ := g.test_index (hl g).charges
  let p' : g.Shot (-Critical.Budget.a*A) := ⟨hk',hy'⟩
  have h' := hw'.self_of_nhds
  have hb₂ := hr h₀' hw' h' hz
  have ht := hu k (p.measured_still h (hl s) hf hw hv hb₁)
    (p'.measured_still h' (hl g) hf hw' hv hb₂) (p.same_still p' hwu hw' _ _)
  have ht' := (abs_sub_abs_le_abs_sub (p'.signedStill h' (direction d) f)
    (p.signedStill h (direction d) f)).trans ((abs_sub_comm ..).le.trans ht)
  refine p'.pinned_ray (hl g) hf hw' hv hb₂ ?_
  linarith only [ht',hp p h hb₁ f hf,end_reserve (hN.trans hn) le_rfl hz hC ha,Real.exp_pos (-A)]

end Gauge
end Critical.Shield.Method.Vary
