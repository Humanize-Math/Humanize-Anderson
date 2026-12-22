import Critical.TransitFreezeSites
import Critical.TransitBorderResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeLawsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def StillRays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N Z C α : ℝ) (r : Rules) : Prop :=
  ∀ (L : ℝ), (4/3)*N ≤ L → L ≤ 2*N →
    ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      ∃ s : Gauge W φ m B (max N (n:ℝ)), ∀ w, Site W φ m B J R N L n w →
      w ∈ r.domain N n ∧
      ∀ f, Controlled Z f → NearLip (s.still Z f) w ∧
        ∀ d ∈ (r.tests N n).good w,
          LocalRay (s.still Z f) w (direction d) (C * Real.exp (-5*α*Z))

theorem StillRays.lawRays (h : StillRays W φ m B J R N Z C α r)
    {ε : ℝ} (hε : Freeze.Tolerance (10*q.δ) ε)
    (hnear : ∀ M : ℝ, N ≤ M → 1/Real.sqrt M ≤ ε)
    (hs : Sight W φ m B J R N Z) (he : IntegerSites W φ m B J R N)
    (ht : 256*q.setup.loss.K*q.setup.M ≤ N)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    LawRays W φ m B J R N Z C α r := by
  intro L hl hu n hn h₁
  obtain ⟨g,hg⟩ := h L hl hu n hn h₁
  refine ⟨g.still Z,?_⟩
  intro w hw
  obtain ⟨v,hv⟩ := hs L hl hu n w hw
  obtain ⟨_,_,hx⟩ := hw.gauge
  have hr : matrixCube (record v.pos w.2.1).G ε := by
    rw [(values v.pos _ hx.valid.toInside).2.2]
    exact Trajectory.Body.cube _ (hx.valid.small.trans (hnear _ hw.bottom))
  refine ⟨(hg w hw).1,?_,(hg w hw).2⟩
  have hL : max N (n:ℝ) ≤ -w.1 :=
    max_le hw.bottom (by linarith only [hw.range.1.2])
  have hM : -w.1 ≤ (n:ℝ)+1 := by linarith only [hw.range.1.1]
  have hi : ⌊max N (n:ℝ)⌋₊ = n := Nat.floor_eq_iff ((Nat.cast_nonneg n).trans (le_max_right _ _)) |>.mpr
    ⟨le_max_right _ _,max_lt h₁ (by linarith)⟩
  rcases hM.eq_or_lt with hM|hM
  · obtain ⟨u,hb⟩ := he L hl hu n hn h₁ g w hw hM v
    have H := g.on_edge v w.2.1 u hv hL (by rw [hi,hM]) (ht.trans hw.bottom) hb
    simp only [stateLaw,Gauge.still,dif_pos v.pos]
    exact g.pinned_edge v w.2.1 u H hL (by rw [hi,hM]) (ht.trans hw.bottom) hε hr hc ha
  have hflo : ⌊-w.1⌋₊ = ⌊max N (n:ℝ)⌋₊ := by
    rw [hi]
    exact (Nat.floor_eq_iff v.pos.le).mpr ⟨(le_max_right _ _).trans hL,hM⟩
  simp only [stateLaw,Gauge.still,dif_pos v.pos]
  exact g.pinned_measure v w.2.1 hv hL hflo hε hr hc ha

theorem still_law_rays (hb : β ≤ 1/100000000)
    (hs : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Supplied)
    (hw : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Works J R)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (he : ∀ᶠ N in atTop, IntegerSites W φ m B J R N)
    (hd : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), StillRays W φ m B J R N Z C α r) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), LawRays W φ m B J R N Z C α r := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  obtain ⟨ε,hε⟩ := Freeze.tolerance (show 0 < 10*q.δ from by have := q.pos; positivity)
  have he := hε.positive
  filter_upwards [eventually_ge_atTop ((1/ε)^2),sight hb hs hw,hd,eventually_ge_atTop T,
    eventually_ge_atTop (256*q.setup.loss.K*q.setup.M)] with Z h0 hz hf ht h₁ N hN
  refine (hf N hN).lawRays hε ?_ (hz N hN) (hT N (ht.trans hN.1)) (h₁.trans hN.1) hc ha

  intro M hM
  have h := Real.le_sqrt_of_sq_le ((h0.trans hN.1).trans hM)
  exact (div_le_iff₀ ((by positivity : 0 < 1 / ε).trans_le h)).mpr
    (by simpa only [mul_comm] using ((div_le_iff₀ he).mp h))

open Critical.Shield.Reset
namespace Border


theorem still_bigger (h : StillRays W φ m B J R N Z C α r) (hc : C ≤ K) :
    StillRays W φ m B J R N Z K α r := by
  intro L hl hu n hn hh
  obtain ⟨s,hs⟩ := h L hl hu n hn hh
  refine ⟨s,?_⟩
  intro w hw
  refine ⟨(hs w hw).1,fun f hf => ⟨((hs w hw).2 f hf).1,?_⟩⟩
  intro d hd t ht
  exact ((hs w hw).2 f hf).2 d hd t ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_lt ht)

/-- Fixed-grid tests suffice. The integral end of each slot uses the
left grid, including its initial heat time and its actual Bernoulli cells. -/
theorem still_reset_rays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), m.ReadyBasis φ (2+1) B →
    Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B →
    β ≤ 1/100000000 → β ≤ 10*q.δ →
    ∀ {R J : ℝ}, 40 ≤ R → (∀ᶠ N in atTop, IncomingFacts W φ m B J R N) →
    (∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Works J R) →
    ∀ {C α : ℝ} {r : Rules}, 10*α ≤ Critical.Budget.tau Critical.Budget.a →
    (∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), StillRays W φ m B J R N Z C α r) →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J R N Z C' α r := by
  filter_upwards [Gauge.exists_large (β := β) W φ,Gauge.supplied W φ,cells W φ] with
    B hg hs h q m hB hseed hb hd R J hr hin hw C α r ha hf
  have he : ∀ᶠ l in atTop, ∃ v : Gauge W φ m B l, v.Works J R := by
    filter_upwards [hg q m hd,hw] with l hl hh
    exact ⟨hl.some,hh _⟩
  have hi := integer hb hr he hin ((h m hB).mono
    (fun _ ht {M} g v x u hu hx => ht g v x u hu (J := J) hx))
  refine ⟨max C (Seed.View.D q), (zero_le_one.trans (Seed.View.one q)).trans
    (le_max_right _ _),still_law_rays hb (hs m hseed hB) hw (le_max_right _ _) ha hi ?_⟩
  filter_upwards [hf] with Z hZ N hN
  exact still_bigger (hZ N hN) (le_max_left _ _)

end Border
end Critical.Shield.Method.Vary
