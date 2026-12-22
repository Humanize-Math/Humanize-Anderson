import PaperAlignment.BlockConstruction
import PaperAlignment.LiftBudget

/-! A scalar cap on the completed arcs alone suffices.
All positions in the current insertion interval are quantified after
the large length threshold. No corrector or endpoint trace is assumed. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Method Method.Vary Alarm.OffBall Alarm.OffBall.Source Method.MeanPath Reset


variable {B L : ℝ} {q : Plan β}

theorem trust_at_prefix (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (A J : ℝ) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord Wn φ q m L B J a → ∀ j ≤ a.r.k,
      withinCap a P (A*a.i.variance) j → priorSafe a P j := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,he⟩ := (uniform_closed Wn φ m L hl d hb hT).exists
  obtain ⟨J',hA,hJ⟩ := ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J)).exists
  have hA' : A ≤ (rateAt l).height φ β J' := by linarith only [hA]
  obtain ⟨e,h,hmean⟩ := he J'
  filter_upwards [Method.MeanPath.trusted hl hb d hh hK hk' hT h (hmean K hm)] with N hN
  intro a ha hr j hj hc
  exact hN a ha (mass_mono hr hJ) j hj fun i hi t ht =>
    (hc i hi t ht).trans_le (mul_le_mul_of_nonneg_right hA' a.i.variance_pos.le)

/-- A single length threshold for all admissible points, meshes and sections. -/
def PointLift (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {q : Plan β} (m : Method q.setup)
    (f : UnitTorusL2) (B A J ε N L : ℝ) : Prop :=
  ∀ p : Record.Point N L, PointBounds p β J →
  ∃ (h : Start φ (Seed.copy Wn 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ),
    Nonempty (Mesh q.setup N (micro (L+1) B p.i)) ∧
    ∀ (r : Mesh q.setup N (micro (L+1) B p.i)) (u : SectionAt r),
      r.Below (m.track Wn φ q p r h) (A*p.i.variance) u.k →
      let y := m.physicalContact Wn φ q p r h u ht hp hd
      |M (Seed.product P) (realEntry (RecordContour.original p φ (Seed.copy Wn 0)) f) -
        M (Seed.product P) (contactEntry y.d (p.g^(5/4:ℝ)) f)| < ε

theorem paper_lift [StandardBorelSpace Ω] [Nonempty Ω]
    (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
    β ≤ 10*q.δ → q.δ ≤ β → m.ReadyBasis φ (L+1) B →
    ∀ (f : UnitTorusL2), Trajectory.RealProbe f →
    ∀ A J ε : ℝ, 0 < ε → ∀ᶠ N in atTop, PointLift Wn φ m f B A J ε N L := by
  filter_upwards [contact_ranges Wn φ,Seed.ready (β := β) φ (Seed.copy Wn 0) hl,
    eventually_gt_atTop (0:ℝ)] with B hc hr hb
  intro q m d hh hd hδ basis f hf A J ε hε
  obtain ⟨T,ht⟩ := hr q
  let K := max 88 q.setup.loss.K
  have hk : 88 ≤ K := le_max_left _ _
  have hk' : q.setup.loss.K ≤ K := le_max_right _ _
  have hl' : 0 ≤ L+1 := by linarith only [hl]
  filter_upwards [trust_at_prefix Wn φ m L hl' d hh hb hδ hu A J,
    lift_threshold (P := Seed.product P) hf (by linarith only [hk] : 0 < K) q.beta hε,
    hc q m f hl' hk basis, eventually_ge_atTop T,eventually_ge_atTop (256:ℝ)]
    with N hN hsm ha hT hn
  intro p hpoint
  obtain ⟨hm,hx,hG⟩ := hpoint
  have hl := p.size.length
  have hi : p.i.length ≤ 2*N := by linarith only [hn,hl]
  have h₀ := (ht N hT p.i hl.ge hi p.size.strength).1
  have a := ha p.i hl.ge hi (by rw [hl]; exact p.size)
  have hfit := a.grid.fits
  have hp : Principal p.kinetic := by
    apply recorded_principal
    intro i j
    exact (hG i j).trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hl])))
  refine ⟨h₀,hfit,hp,hd,h₀.grid_exists,?_⟩
  intro r u hcap
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hh' := m.below_supply Wn φ q p r h₀ hfit hp hd x (A*p.i.variance)
    (u.stop.trans (Nat.le_succ _)) hcap
  have ht' := hN _ hl ⟨N,p,r,h₀,hfit,hp,hd,hm,hx,hG,rfl⟩ u.k u.stop hh'
  have hs : m.PrefixSafe Wn φ q p r h₀ u x := by
    refine ⟨hx,fun k hk t => ?_⟩
    let b := Seed.sample φ (Seed.copy Wn 0) B p.i p.c p.kinetic
    exact (measureReal_mono (m.alarms Wn r (Readout.reference p) h₀.good.2.1.1 b k t)).trans
      ((ht' k hk).safe t)
  exact hsm p (Seed.copy Wn 0) φ _
    ⟨m.stopAt Wn φ q p r h₀ u f basis a hp hd hf hk' hs⟩ u.short

theorem constructed_lift [StandardBorelSpace Ω] [Nonempty Ω]
    (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L)
    (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      β ≤ 10*q.δ ∧ q.δ ≤ β ∧ m.ReadyBasis φ (L+1) B ∧
      ∀ (f : UnitTorusL2), Trajectory.RealProbe f →
      ∀ A J ε : ℝ, 0 < ε → ∀ᶠ N in atTop, PointLift Wn φ m f B A J ε N L := by
  filter_upwards [paper_lift Wn φ L hl hu] with B he
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,_,hb,_,⟨d⟩,_⟩ :=
    Method.common_basis φ L B (fun _ : Fin 1 => pulse φ) (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1) (H := 104)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one (by norm_num)
  exact ⟨q,m,hd,hδ,hb,he q m d (by linarith only [hh]) hd hδ hb⟩

#print axioms constructed_lift
end Critical.Shield.Spatial
