import Critical.TransitCloudMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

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


open Alarm.OffBall Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

private theorem past_law {n : ℝ} (s : Gauge W φ m B A) (hn : 0 < n) (he : n = (⌊A⌋₊:ℝ))
    {w : Input} (g : s.Room w) (hg : -w.1 = A)
    (r : Mesh q.setup A (micro (2+1) B (record s.pos w.2.1).i))
    (ht : r.t = s.grid.t) (hk : r.k = s.grid.k) (k u f : ℕ) (D : ℝ)
    (hs : let p := record s.pos w.2.1
      (supply P).real {z | ¬ Cloud.CompactPast r (m.masksAt W φ p.i r
        p.kinetic (Readout.reference p) hn p.c z) k u f p.i.length} ≤ D) :
    (ν₀).real {z | ¬ Cloud.CompactPast s.grid (fun l => g.mask l z) k u f A} ≤ D := by
  let p := record s.pos w.2.1
  let F z := m.masksAt W φ p.i r p.kinetic (Readout.reference p) hn p.c (restore W z)
  have heq : F = (fun z l => g.mask l z) :=
    funext fun z => funext fun l => coupled_mask s hn he g hg r ht hk z l
  have hh : (ν₀).real {z | ¬ Cloud.CompactPast r (F z) k u f p.i.length} ≤ D :=
    (m.compact_law W φ p.i r p.c p.kinetic (Readout.reference p) hn k u f p.i.length).le.trans hs
  have eq : p.i.length = A := record_length _ _
  rw [eq,heq] at hh
  simpa only [Cloud.CompactPast,ht,hk] using hh

theorem cloud_mesh (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {rates : Contact.Rates} {e : TailRange}
    (h : PeelControl W φ q m 2 B J rates e)
    (hb : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {k : ℕ},
      let p := record s.pos w.2.1
      ∀ (r : Mesh q.setup A (micro (2+1) B p.i)) (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
      r.t = s.grid.t → r.k = s.grid.k → k ≤ r.k →
      let G := matrixCube_of_upper p.symm p.cube
      let Z := p.i.y*Real.sqrt p.G.det/p.i.length - 1
      ObservedRecord W φ q m 2 B J rates (physical W φ m (2+1) B A p.i p.c Z G hn r) k →
      ∀ (g : s.Room w), -w.1 = A → (ν₀).real {z | ¬ Cloud.CompactPast s.grid
        (fun l => g.mask l z) k n f A} ≤ Real.exp (-H*A) := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.cloud_local (H := H+10) (by norm_num) hb d (by positivity) hc hT hh hk hK hk'
  obtain ⟨n,hn,hp⟩ := m.compact_past W φ d.profiles
    (by norm_num : (0:ℝ) ≤ 2+1) hb hH hκ
  refine ⟨n,hn,fun f => ?_⟩
  filter_upwards [hp f,eventually_ge_atTop T]
    with A ha ht s w k p r hr hst hsk hbound G Z hobs g hg
  have he : Cloud.LocalPrice W φ (physical W φ m (2+1) B A p.i p.c Z G hr r) k κ (H+10) :=
    h₁ (ht.trans_eq (record_length s.pos w.2.1).symm) hbound hobs
  have h₂ := ha (c := p.c) (x := Z) G hr r hobs.1.origin hobs.2.1 he
  exact past_law (n := (⌊p.i.length⌋₊:ℝ)) s hr
    (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) (record_length s.pos w.2.1))
    g hg r hst hsk k n f (Real.exp (-H*A)) h₂

def ObservedMesh (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (rates : Contact.Rates)
    (s : Gauge W φ m B A) (w : Input) (k : ℕ) : Prop :=
  let p := record s.pos w.2.1
  let G := matrixCube_of_upper p.symm p.cube
  let Z := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  ∃ (r : Mesh q.setup A (micro (2+1) B p.i)) (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
    r.t = s.grid.t ∧ r.k = s.grid.k ∧
    ObservedRecord W φ q m 2 B J rates (physical W φ m (2+1) B A p.i p.c Z G hn r) k

theorem cloud_seen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {rates : Contact.Rates} {e : TailRange}
    (h : PeelControl W φ q m 2 B J rates e)
    (hb : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {k : ℕ}, k ≤ s.grid.k →
      ObservedMesh W φ m B J rates s w k →
      ∀ (g : s.Room w), -w.1 = A → (ν₀).real {z | ¬ Cloud.CompactPast s.grid
        (fun l => g.mask l z) k n f A} ≤ Real.exp (-H*A) := by
  obtain ⟨n,hn,hs⟩ := cloud_mesh W φ m h hb d hH hc hT hh hk hK hk'
  refine ⟨n,hn,fun f => ?_⟩
  filter_upwards [hs f] with A ha s w k hbound hobs g hg
  obtain ⟨r,hr,ht,hk,ho⟩ := hobs
  exact ha s (w := w) (k := k) r hr ht hk (hbound.trans_eq hk.symm) ho g hg

end Gauge
end Critical.Shield.Method.Vary
