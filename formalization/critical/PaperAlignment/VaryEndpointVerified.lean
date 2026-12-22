import PaperAlignment.VaryEndpointMarks

/-! Compact approximants carrying the simultaneous probabilistic
qualification required by the short-test estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointVerifiedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}




namespace Walk
variable {j : ℕ} {C α : ℝ}

theorem shadow_vertex (hb : 0 < α) (ha : 20*α ≤ 1) (hc : 0 ≤ C)
    (hl : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), LawRays W φ m B J b.B N Z C α r) :
    let D := C + 33*r.K
    ∀ᶠ j in atTop, ∀ {k : ℕ} {f : VaryEndpoint.Frame} (p : Walk W m B f b k)
      {A H : ℝ}, p.Control J A H r → k ≤ j → j < f.i.last →
      ∀ z, (p.plan A).Safe z → Inside f.i.length (f.body z) →
      dist (lawHomeo.symm (f.law φ W z)) (lawHomeo.symm (p.vertex z j)) ≤
        2*D*Real.exp (-α*scale j) := by
  intro D
  have hd : 0 < D := by dsimp [D]; linarith only [hc,r.size]
  have hbound := RealAxis.eventual_resets (φ := φ) (W := Seed.copy W 0) hb ha hd
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (scale_tendsto.eventually
    (hl.and (hbound.and (eventually_ge_atTop (1:ℝ)))))
  filter_upwards [eventually_ge_atTop j₀,Paths.shadow (X := Laws) hd hb] with j hj hh
  intro k f p A H h hk hlast z hz hi
  rw [← terminal (p := p)]
  refine hh _ hlast.le (fun n => lawHomeo.symm (p.vertex z n)) ?_
  intro n hn hlast'
  obtain ⟨hR,ht,hs⟩ := h₀ n (hj.trans hn)
  have he : ∀ l ≤ f.i.last-n, p.Stem J A r l z := by
    intro l hl'
    have hlen : l ≤ (p.plan A).k := by
      change l ≤ f.i.last+1-k
      omega
    exact h.stem hlen hz.1 (fun i hi => hz.2 i (hi.trans hlen))
  exact (ht (h.reset (hk.trans hn) hlast' hi he hs hc hR)).mesh.bound


end Walk

def Verified (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B J T D α : ℝ) (k : ℕ) (f : VaryEndpoint.Frame) (z : ℝ) : Prop :=
  ∀ j, k ≤ j → j < f.i.last →
    ∃ w : Record.Box, Allowed W φ m B J T (scale j) (w.point j 2 (by norm_num)) ∧
      dist (lawHomeo.symm (f.law φ W z)) (coarse φ W j w) ≤ D*Real.exp (-α*scale j)

variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
theorem verify (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (hb : 0 < α) (ha : 20*α ≤ 1) (hT : 5*b.B ≤ T)
    (hl : LensWindow W φ m B J b.B α r)
    (h : ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k, p.Control J A H r) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ I : Shooting.Interval, I.1 < I.2 ∧
      ∀ z ∈ Shooting.points I, Verified φ W m B J T D α k (x n) z := by
  obtain ⟨C,hC,hL⟩ := hl
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((Walk.shadow_vertex hb ha hC hL).and (selected_marks W φ m r B J H))
  refine ⟨2*(C+33*r.K),by linarith only [r.size,hC],?_⟩
  filter_upwards [h,eventually_ge_atTop j₀] with k hk hkj
  filter_upwards [hk,hw.width b] with n hn hi
  obtain ⟨p,hp⟩ := hn
  let v := p.plan A
  let S : Shooting.Strips v.B v.F v.I v.k := hp.strips
  let I := Shooting.nested v.B v.F v.I v.k
  have hI : Shooting.Admissible v.B v.F v.I v.k I := S.admissible _ le_rfl
  have hlt : I.1 < I.2 := by
    apply hI.band.ordered.lt_of_ne
    intro he
    have hleft := hI.band.left
    rw [he,hI.band.right] at hleft
    linarith only [hleft,S.pos]
  refine ⟨I,hlt,?_⟩
  intro z hz j hj hl'
  have hs : v.Safe z := ⟨hI.sub hz,fun i hi => hI.earlier i hi z hz⟩
  obtain ⟨hbound,hmark⟩ := h₀ j (hkj.trans hj)
  obtain ⟨w,he,ha'⟩ := hmark p hp hT hj hl' z hs
  refine ⟨w,ha',?_⟩
  rw [he]
  exact hbound p hp hj hl' z hs ((x n).inside (hi z hs.1))

end Critical.Shield.Method.Vary.MatrixStart
