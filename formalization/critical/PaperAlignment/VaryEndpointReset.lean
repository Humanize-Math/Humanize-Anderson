import PaperAlignment.VaryEndpointSelection
import Critical.TransitResetJoin

/-! Real law comparison on each strip of a physical varying-matrix
trajectory. The last scale includes the first (non-dyadic) piece. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointLawResetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open RealAxis (LawSteps)
variable {C α Z σ : ℝ} {j : ℕ}

def vertex (p : Walk W m B f b k) (z : ℝ) (j : ℕ) : Law :=
  if j < f.i.last then stateLaw W φ (f.i.stopLength (f.i.last-j+1))
    (p.state (f.i.last-j+1) z)
  else f.law φ (Seed.copy W 0) z

variable {p : Walk W m B f b k} (h : p.Control J A H r)
include h

theorem Control.sites (hn : n < f.i.last+1-k) {z : ℝ} (hs : p.Stem J A r n z) :
    OnSites W φ m B J b.B (p.run.chain n hn) (p.state n z) := by
  obtain ⟨ha,s,hs⟩ := hs
  have he := f.i.stop_separation h.length (show n ≤ f.i.last by omega)
  have hp := (p.run.gauge n hn).pos
  have hw := h.tests n hn
  have hf := h.follows n hn
  obtain ⟨F,hF⟩ := hw.mean.signals hw.tube hf hw.incoming h.beta he.2 h.size h.rate hs
    (hw.pair he.1 he.2 _ hf s _ _ hs)
  have hlt : f.i.stopLength (n+1) < f.i.stopLength n := by linarith only [he.1,hp]
  have hh := hF.tests hw.tube hf h.beta he.2 hlt (p.run.gauge n hn)
  have h₀ := (hh.close hw.ready hf he.1 he.2 h.clock ha).1
  have hall := h₀.gate hw.gain (hf.2.1 (p.state n z)).count he.2
  intro j hj l hslot hclose a hu
  have hw' := (hall.reach hj hu).at_time le_rfl hu le_rfl
  exact Site.of_kept hw.tube h.beta he.2 hs.toCheckAt hj hu hw' hslot (hclose a hu)

theorem Control.law_step (hn : n < f.i.last+1-k) {z : ℝ} (hs : p.Stem J A r n z)
    (hr : LawRays W φ m B J b.B (f.i.stopLength (n+1)) Z C α r)
    (hz : 1 ≤ Z) (hc : 0 ≤ C) :
    ∃ c : ℕ, (c:ℝ) ≤ r.K*(f.i.stopLength (n+1))^5 ∧ LawSteps φ (Seed.copy W 0)
      (stateLaw W φ (f.i.stopLength (n+1)) (p.state (n+1) z))
      (stateLaw W φ (f.i.stopLength n) (p.state n z)) Z C α c := by
  obtain ⟨hl,hh⟩ := f.i.stop_separation h.length (show n ≤ f.i.last by omega)
  obtain ⟨c,hc',hc''⟩ := hr.walk (h.follows n hn) hl hh (h.sites hn hs) hz hc
  rw [p.next hn]
  exact ⟨c,(Nat.cast_le.mpr hc').trans ((h.follows n hn).2.1 (p.state n z)).count,hc''⟩

theorem Control.reset (hj : k ≤ j) (hl : j < f.i.last)
    {z : ℝ} (hx : Inside f.i.length (f.body z))
    (hs : ∀ n ≤ f.i.last-j, p.Stem J A r n z)
    (hz : 1 ≤ Critical.scale j) (hc : 0 ≤ C)
    (hr : ∀ N ∈ Icc (Critical.scale j) (2*Critical.scale j), LawRays W φ m B J b.B N (Critical.scale j) C σ r) :
    RealAxis.Resets φ (Seed.copy W 0) (p.vertex z j) (p.vertex z (j+1)) (Critical.scale j) (C+33*r.K) σ := by
  have hi := h.length
  have hp := scale_pos j
  have hK : 0 ≤ r.K := by linarith only [r.size]
  have hC : C ≤ C + 33*r.K := by linarith only [hK]
  have he := Batch.dyadic_index hl
  have hn : f.i.last-j < f.i.last+1-k := by omega
  obtain ⟨c,hc',hsteps⟩ := h.law_step hn
    (hs _ le_rfl) (hr _ (by rw [he]; exact ⟨le_rfl,by linarith only [hp]⟩)) hz hc
  rw [he] at hc'
  rw [vertex,if_pos hl,vertex]
  rcases Nat.eq_or_lt_of_le hl with hlast|hinner
  · have hhi : f.i.stopLength 1 ≤ 2*Critical.scale j := by
      have hh := (Batch.gate_clock hi).2.2
      rwa [← hlast,scale_succ,mul_comm (Critical.scale j)] at hh
    have hn' : 0 < f.i.last+1-k := by omega
    obtain ⟨c₀,hc₀,hr₀⟩ := h.law_step hn'
      (hs _ (Nat.zero_le _)) (hr _ ⟨f.i.stop_lower hi hl (by omega),hhi⟩) hz hc
    rw [show f.i.last-j = 1 by omega] at hsteps ⊢
    rw [if_neg (not_lt.mpr hlast.ge)]
    have heq : stateLaw W φ (f.i.stopLength 0) (p.state 0 z) = f.law φ (Seed.copy W 0) z := by
      change stateLaw W φ f.i.length (f.body z) = _
      rw [stateLaw,dif_pos f.i.length_pos,f.record_law _ _ hx]
    rw [← heq]
    apply ((hsteps.append hr₀).charge hC).close
    have hpos : 0 ≤ f.i.stopLength 1 := hp.le.trans (f.i.stop_lower hi hl (by omega))
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hhi 5) hK
    rw [Nat.cast_add]
    change (c₀:ℝ) ≤ r.K*f.i.stopLength 1 ^ 5 at hc₀
    linarith only [hc',hc₀,hpow,mul_nonneg hc (pow_nonneg hp.le 5)]
  rw [if_pos hinner,show f.i.last-(j+1)+1=f.i.last-j by omega]
  exact (hsteps.charge hC).close (hc'.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc,hK]) (pow_nonneg hp.le 5)))

end Walk
end Critical.Shield.Method.Vary.MatrixStart
