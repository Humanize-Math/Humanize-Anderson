import Critical.TransitSeedInset

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSeedLawsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Directional estimates involve only the fixed-grid expected function,
also defined on an open neighborhood of either end of the strip. -/
def FaceRays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N Z C α : ℝ) (r : Rules) : Prop :=
  ∀ (L : ℝ), (4/3)*N ≤ L → L ≤ 2*N →
    ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      ∃ s : Gauge W φ m B (max N (n:ℝ)), ∀ w, Site W φ m B J R N L n w →
      w ∈ r.domain N n ∧
      ∀ f, Controlled Z f → NearLip (s.test Z f) w ∧
        ∀ d ∈ (r.tests N n).good w,
          LocalRay (s.test Z f) w (direction d) (C * Real.exp (-5*α*Z))

def IntegerSites (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ (L : ℝ), (4/3)*N ≤ L → L ≤ 2*N →
    ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
    ∀ (s : Gauge W φ m B (max N (n:ℝ))) (w : Input), Site W φ m B J R N L n w →
    -w.1 = (n:ℝ)+1 → ∀ v : Gauge W φ m B (-w.1),
      ∃ u : Mesh q.setup (-w.1) s.startTime, s.EdgeSites v w.2.1 u

theorem FaceRays.lawRays (h : FaceRays W φ m B J R N Z C α r)
    (hs : Sight W φ m B J R N Z) (he : IntegerSites W φ m B J R N)
    (ht : 256*q.setup.loss.K*q.setup.M ≤ N)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    LawRays W φ m B J R N Z C α r := by
  intro L hl hu n hn h₁
  obtain ⟨g,hg⟩ := h L hl hu n hn h₁
  refine ⟨g.test Z,?_⟩
  intro w hw
  obtain ⟨v,hv⟩ := hs L hl hu n w hw
  refine ⟨(hg w hw).1,?_,(hg w hw).2⟩
  have hL : max N (n:ℝ) ≤ -w.1 :=
    max_le hw.bottom (by linarith only [hw.range.1.2])
  have hM : -w.1 ≤ (n:ℝ)+1 := by linarith only [hw.range.1.1]
  have hi : ⌊max N (n:ℝ)⌋₊ = n := Nat.floor_eq_iff ((Nat.cast_nonneg n).trans (le_max_right _ _)) |>.mpr
    ⟨le_max_right _ _,max_lt h₁ (by linarith)⟩
  rcases hM.eq_or_lt with hM|hM
  · obtain ⟨u,hb⟩ := he L hl hu n hn h₁ g w hw hM v
    have H := g.on_edge v w.2.1 u hv hL (by rw [hi,hM]) (ht.trans hw.bottom) hb
    refine ⟨H.anchor,?_,H.sized hc ha,?_⟩
    · rw [stateLaw,dif_pos v.pos]
      exact H.law
    intro f hf
    rw [Gauge.test,dif_pos v.pos]
    exact g.measured_edge v w.2.1 u H hL hf
  have hflo : ⌊-w.1⌋₊ = ⌊max N (n:ℝ)⌋₊ := by
    rw [hi]
    exact (Nat.floor_eq_iff v.pos.le).mpr ⟨(le_max_right _ _).trans hL,hM⟩
  refine ⟨hv.anchor,?_,hv.sized hc ha,?_⟩
  · rw [stateLaw,dif_pos v.pos]
    exact hv.law
  intro f hf
  rw [Gauge.test,dif_pos v.pos]
  exact g.measured v hv hL hflo hf

theorem law_rays (hb : β ≤ 1/100000000)
    (hs : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Supplied)
    (hw : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Works J R)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (he : ∀ᶠ N in atTop, IntegerSites W φ m B J R N)
    (hd : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), FaceRays W φ m B J R N Z C α r) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), LawRays W φ m B J R N Z C α r := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  filter_upwards [sight hb hs hw,hd,eventually_ge_atTop T,
    eventually_ge_atTop (256*q.setup.loss.K*q.setup.M)] with Z hz hf ht h₁ N hN
  exact (hf N hN).lawRays (hz N hN) (hT N (ht.trans hN.1)) (h₁.trans hN.1) hc ha

end Critical.Shield.Method.Vary
