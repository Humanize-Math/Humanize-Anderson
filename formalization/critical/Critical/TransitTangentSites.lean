import Critical.TransitTangentSigned
import Critical.TransitLensRules
import Critical.ScoreBoundary
import Critical.MeterSites

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Critical.Budget

def SignedTracks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) (n : ℕ)
    (w : Input) (d : State) : Prop :=
  ∀ {Z L : ℝ}, N ∈ Icc Z (2*Z) → (4/3)*N ≤ L → N < (n:ℝ)+1 →
    Vary.Site W φ m B J R N L n w →
    ‖direction d‖ ≤ Real.exp (8*max N (n:ℝ)) ∧
    ∀ g : Gauge W φ m B (max N (n:ℝ)), ∀ p : g.Shot (-Critical.Budget.a*Z),
      ∀ h : g.Room w, ∀ f, Controlled Z f →
        |p.signedTest h (direction d) f| ≤ (C/2)*Real.exp (-5*α*Z)

private theorem spare (hN : 40 ≤ N) (hn : N ≤ A) (hz : N ∈ Icc Z (2*Z))
    (hC : 1 ≤ C) (hα : 10*α ≤ tau Critical.Budget.a) :
    5*Real.exp (-A) ≤ (C/2)*Real.exp (-5*α*Z) := by
  have hZ : 0 ≤ Z := by linarith only [hN,hz.2]
  have h : 10 ≤ Real.exp (-5*α*Z- -A) := by
    unfold tau Critical.Budget.a at hα
    linarith only [hN,hn,hz.1,mul_le_mul_of_nonneg_right hα hZ,Real.add_one_le_exp (-5*α*Z- -A)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h,mul_le_mul_of_nonneg_right hC (Real.exp_pos (-5*α*Z)).le]

theorem signed_tracks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (hb : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {C α : ℝ} {n : ℕ} {w : Input} {d : State},
        1 ≤ C → 10*α ≤ tau Critical.Budget.a →
        SignedTracks W φ m B J R N C α n w d → Tracks W φ m B J R N C α n w d := by
  obtain ⟨T,ht⟩ := hc
  obtain ⟨U,hu⟩ := eventually_atTop.mp (large_tests W φ m B hb)
  filter_upwards [rooms W φ m B J R,eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    eventually_ge_atTop (2*U),eventually_ge_atTop (40:ℝ)] with N hroom hT hK hU hN hh
  intro C α n w d hC hα hd Z L hz h₁ h₂ hs g f hf
  let A := max N (n:ℝ)
  have hn : N ≤ A := le_max_left _ _
  have hA : A ≤ -w.1 := max_le hs.bottom (by linarith only [hs.range.1.2])
  have he : ⌊A⌋₊ = n := (Nat.floor_eq_iff g.pos.le).mpr
    ⟨le_max_right _ _,max_lt h₂ (by linarith)⟩
  have hw := hroom g he hn w hA hs
  have h := hw.self_of_nhds
  have hl := hu Z (by linarith only [hU,hz.2]) A
    ⟨hz.1.trans hn,by linarith only [hA,hs.top,hs.short,hz.2]⟩ g
  obtain ⟨hk,hy⟩ := g.test_index hl.charges
  let p : g.Shot (-Critical.Budget.a*Z) := ⟨hk,hy⟩
  obtain ⟨hv,hr⟩ := hd hz h₁ h₂ hs
  refine p.signed_ray hl hf hw hv ?_ ?_
  · obtain ⟨hi,hj⟩ := g.meter_index (hA.trans hs.top) (by linarith only [hs.short,hn])
    have hex := hh.strict hn he rfl hw h hs ⟨hi,hj⟩
    have h₀ : -Critical.Budget.a*Z ≤ -β*L := by
      unfold Critical.Budget.a
      linarith only [mul_le_mul_of_nonneg_right hb (g.pos.le.trans (hA.trans hs.top)),
        hs.short,hz.2,hN]
    have hle := g.grid.first_le (h₀.trans hj.2)
    refine h.safe_price hk (hK.trans hn) ?_ (fun l hlt i => hex l (hlt.trans_le hle) i)
    have hlen : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have ha := hn.trans (hA.trans hlen.ge)
    have hclip := ht h.data.i (hT.trans ha) h.data.size.strength
    refine hclip.trans (Real.exp_le_exp.mpr ?_)
    rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hA.trans hlen.ge)
      (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])
  linarith only [hr g p h f hf,spare hN hn hz hC hα]

end Gauge
end Critical.Shield.Method.Vary
