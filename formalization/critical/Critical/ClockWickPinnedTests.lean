import Critical.ClockWickNorm

/-! The five remaining connected and binary contraction bounds imply the generator tests on the strip. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix

structure Pinned (r : b.Retained) (G : KineticMatrix) (j : ℕ) (t A H : ℝ) : Prop where
  three : PairSize G t (triangleError r G j t) A
  one : PairSize G t (meanError r G j t) A
  two : ThirdSize G t (binaryError r G j t) H
  four : ThirdSize G t (boxError r G j t) H
  linear : ThirdSize G t (linearError r G j t) H

def PinnedSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    Pinned r G j t (pairPrice N C p.ω p.l p.u t) (thirdPrice N C p.ω p.l p.u t)


theorem PeelControl.pinned_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) → p.ω ≤ 1 →
        PinnedSources p → LocalSources p := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.transport (scope:=scope) hb d)
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [h.charged_sources (scope:=scope) hb d hδ,hc,
    eventually_ge_atTop X,eventually_ge_atTop (1:ℝ)] with N hp hc hX' hN
  intro b hl hu hv C D K G r p hC hk hcap hs hG hω hf
  have hn := zero_lt_one.trans_le hN
  have hw : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hN)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2.1) p.rate)
  apply hp b hl hu hv p hC hk hcap hs hG hω
  refine ⟨hf.1,hf.2.1,?_⟩
  intro j hj t ht hu
  have h₀ := hX _ (hX'.trans hl) b rfl hv r j hj t ht p.cube
  have hh := (margin (u:=p.u) hn hc p.unit p.rate hω hw he ((r.before hj).trans ht.1.le)).1
  have hz : 0 ≤ threshold N (r.logRadius 0) t := by
    have := tiny_pos hn
    unfold WickPrefix.threshold
    positivity
  have hs := (threshold_mono hn hl (r.logRadius 0) t).trans
    ((le_mul_of_one_le_left hz (by norm_num : (1:ℝ) ≤ 2000000000000)).trans hh)
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := hf.2.2 _ hj t ht hu
  exact ⟨a₁,a₂,fun k => ⟨(h₀ k).1.trans hs,fun i l => ((h₀ k).2 i l).trans hs⟩,a₃,a₄,a₅⟩

end Critical.Shield.Method

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profilePinnedDataFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical


structure PinnedData (s : Gauge W φ m B L) (x : State) (K N δ : ℝ) where
  visit : Visit (supply P) (fun _ : Course (Space Ω) m => True)
  source : visit.p = s.sample x
  retained : visit.Retained
  C : ℝ
  D : ℝ
  data : Trim retained (Trajectory.Body.G x) (1/(16*Real.pi^2)) C D N K δ
  interior : PinnedSources data
  slow : data.ω ≤ 1
  begin_lo : Real.log N/200 ≤ data.time 0 + L
  begin_hi : data.time 0 + L ≤ Real.log N/32

namespace PinnedData
variable (p : s.PinnedData x K N δ)

def finish := p.data.time p.data.n

def finalValue :=
  Real.sqrt (Trajectory.Body.G x+TwoLoop.Physical.shift p.retained
    (p.data.index p.data.n) p.finish).det /
      (d₀*p.retained.profile (p.data.index p.data.n) p.finish)

def Aligned (y : ℝ) (rates : Contact.Rates) (J : ℝ) : Prop :=
  p.visit.p.r.logPoint (p.visit.j+1) ≤ y ∧
  capAmount rates φ β J ≤ p.C/2*p.data.ω ∧ 256 ≤ p.C ∧ 2*(|rates.L| *(2*Real.pi)^2) ≤ p.C


theorem certify (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {K L R y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R →
      ∀ p : s.PinnedData x K N δ, p.Aligned y rates J →
      ∃ u : s.GeneratorData x K N δ, u.Aligned y rates J ∧
        u.finish = p.finish ∧ u.finalValue = p.finalValue := by
  filter_upwards [h.pinned_sources (scope := fun _ => True) hb d hδ,
    eventually_ge_atTop (1024:ℝ)] with N hp hN
  intro K L R y s x hl hu hx hi ht p ha
  obtain ⟨v,he,r,C,D,g,hf,hω,h₁,h₂⟩ := p
  obtain ⟨hy,hcap,hc,hk⟩ := ha
  have hh : v.p.i.length = L := by rw [he,s.at_length]
  have ha : AdmissibleRecord W φ q m 2 B J v.p := by rw [he]; exact s.valid hx
  have hv : ObservedRecord W φ q m 2 B J rates v.p v.j := by
    rw [← he] at hi ht
    have h₀ : withinCap v.p P (rates.height φ β J*v.p.i.variance) (v.j+1) := by
      intro k h₁ t h₂
      have hh := ht k (h₁.le.trans v.inside) t h₂
        (h₂.2.trans ((v.p.r.logPoint_mono h₁).trans hy))
      exact hh.trans_lt (mul_lt_mul_of_pos_right
        (by linarith only [hi.gap,hi.large] : 5*R < rates.height φ β J) v.p.i.variance_pos)
    exact ⟨ha,hi.reliable.2 _ v.inside.le (fun k h₁ => h₀ k (Nat.lt_succ_of_lt h₁)),h₀⟩
  have hg : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hN,hl]))))
  have hu' := hp v (hl.trans_eq hh.symm) (hh.le.trans hu) hv g hc hk hcap (Trajectory.Body.symm x) hg hω hf
  let p : s.GeneratorData x K N δ := ⟨v,he,r,C,D,g,hu',hω,h₁,h₂⟩
  exact ⟨p,⟨hy,hcap,hc,hk⟩,rfl,rfl⟩

end PinnedData
end Gauge
end Critical.Shield.Method.Vary

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pinnedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Reset (IncomingFacts)

def PinnedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (rates : Contact.Rates) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      ∀ _hx : Depart s x J R (-β*L) u (s.sample x).r.k,
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        ∀ _hz : Trajectory.Body.Safe β J (-t) (p.piece x j t),
        ∃ (v : Gauge W φ m B (-t)) (a : s.PinnedData x r.K N r.δ)
          (b : v.PinnedData (p.piece x j t) r.K N r.δ),
          Through (v.sample (p.piece x j t)) P (-β*L) R ∧
          a.Aligned (-β*L) rates J ∧ b.Aligned (-β*L) rates J ∧ a.finish = b.finish ∧
          p.Observe x U r.K N r.δ r.c j t a.finalValue b.finalValue

theorem PinnedTests.generator (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m)
    (hb : 0 < B) {tail : TailRange} (hc : PeelControl W φ q m 2 B J rates tail)
    (r : Rules)
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r)
    (hf : ∀ᶠ N in atTop, PinnedTests W φ m B J R N r rates) :
    ∀ᶠ N in atTop, GeneratorTests W φ m B J R N r rates := by
  filter_upwards [hg,hf,Gauge.PinnedData.certify hc hb d r.power] with N hG hF h₀
  intro L hl hu p hp s x u hx U j h₁ t h₂ he hz
  obtain ⟨v,a,b,hv,ha,hb',hh,ho⟩ := hF hl hu p hp s x u hx j h₁ t h₂ he hz
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes h₁ h₂
  have ha' := hG.inward s (hn.trans hL) hx.valid
  have hν := hG.inward v hn hz
  obtain ⟨a',h₃,he₁,he₂⟩ := h₀ (hn.trans hL) hu hx.valid ha' hx.cap a ha
  obtain ⟨b',h₄,hf₁,hf₂⟩ := h₀ hn (hL.trans hu) hz hν hv b hb'
  exact ⟨v,a',b',hv,h₃,h₄,he₁.trans (hh.trans hf₁.symm),by rw [he₂,hf₂]; exact ho⟩

end Critical.Shield.Method.Vary
