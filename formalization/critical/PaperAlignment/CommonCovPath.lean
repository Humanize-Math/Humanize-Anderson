import PaperAlignment.CommonCovLimit

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 
set_option maxHeartbeats 1300000

def ActualTails (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (C c D M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ ActualFall W φ m B hσ hu C c M ∧
  ∀ (s : Gauge W φ m B M) {J : ℝ} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
    {y : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Face (s.sample x) t i → Solution (s.sample x) i t y →
    t ≤ -β*M → Bounded y hσ hu D

theorem ActualTails.interior (h : ActualTails W φ m B hσ hu C c D M)
    (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (ht : t < -β*M)
    (hf : Face (s.rolling M x) t i) :
    ∃ y, Solution (s.rolling M x) i t y ∧
      Falls (supply P) (paperHeatEntry y hσ hu) (Real.exp t) C c ∧ Bounded y hσ hu D := by
  obtain ⟨s'⟩ := h.1
  obtain ⟨hf',hh⟩ := rolling_face s s' x hl he ht hf
  have ha := s.rolling_sync s' x hl he
  obtain ⟨y,hz⟩ := actual_on s' hx hf'
  exact ⟨y,⟨hz.symbol.trans ha.symbol.symm,hz.phase.trans (ha.phase i hh).symm,
    hz.time,hz.short,hz.unit,hz.potential⟩,h.2.1 s' hx hf' hz,h.2.2 s' hx hf' hz ht.le⟩

theorem rolling_tails (s : Gauge W φ m B N) (hM : M = (⌊N⌋₊:ℝ)+1)
    (hb : ∀ l ≥ N, ActualTails W φ m B hσ hu C c D l) (hx : Trajectory.Body.Safe β J M x)
    (ht : t ≤ -β*M) (hi : Face (s.rolling M x) t i) (hy : Solution (s.rolling M x) i t y) :
    Falls (supply P) (paperHeatEntry y hσ hu) (Real.exp t) C c := by
  have hn : N < M := (Nat.lt_floor_add_one N).trans_eq hM.symm
  have hm := s.pos.trans hn
  let f := approach x M
  let T := Slice β J N M x
  have he : f M = x := arrive x hm
  obtain ⟨hl,hU⟩ := neighborhood hx s.pos hn
  have hf : ContinuousOn f T := (approach_cont x M s.pos).mono
    (fun _ hl => hl.1.1)
  have hlo (l) (h : l ∈ T) : N ≤ l := h.1.1
  have hhi (l) (h : l ∈ T) : l ≤ (⌊N⌋₊:ℝ)+1 := h.1.2.trans_eq hM
  have hs (l) (h : l ∈ T) : Trajectory.Body.Safe β J l (f l) := h.2
  have hv : ∀ᶠ l in 𝓝[<] M, l ∈ T ∧ l < M :=
    (Eventually.filter_mono hU self_mem_nhdsWithin).and self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently hv.frequently
  let D := Insert.insert M (Set.range r)
  have hd : D ⊆ T := by
    rintro l (h|⟨n,rfl⟩)
    · exact h.symm ▸ hl
    exact (hr' n).1
  have hr₀ n : r n ∈ D := mem_insert_of_mem _ (mem_range_self n)
  have h₁ n : ⌊r n⌋₊ = ⌊N⌋₊ := by
    apply le_antisymm _ (Nat.floor_mono (hlo _ (hr' n).1))
    have hh := (Nat.floor_le (s.pos.le.trans (hlo _ (hr' n).1))).trans_lt
      ((hr' n).2.trans_eq hM)
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have h₂ n : t < -β*r n := ht.trans_lt (mul_lt_mul_of_neg_left
    (hr' n).2 (neg_neg_of_pos q.beta))
  have h₃ n : Face (s.rolling (r n) (f (r n))) t i := ⟨hi.bound,hi.inside⟩
  have h₄ n := (hb _ (hlo _ (hr' n).1)).interior s (hs _ (hr' n).1)
    (hlo _ (hr' n).1) (h₁ n) (h₂ n) (h₃ n)
  choose Y hY using h₄
  have hd' : D.Countable := (Set.countable_range r).insert M
  have hM' : M ∈ D := mem_insert _ _
  have hf' := hf.mono hd
  have hlow (l) (h : l ∈ D) := hlo l (hd h)
  have hhi' (l) (h : l ∈ D) := hhi l (hd h)
  have hs' (l) (h : l ∈ D) := hs l (hd h)
  have hlim : Tendsto r atTop (𝓝[D] M) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.mono_right nhdsWithin_le_nhds,.of_forall hr₀⟩

  obtain ⟨U,hU',hv⟩ := KernelPath.rotating_inverse s hf' hlow hhi' hs' hd' hi.bound hi.inside
  refine Falls.limit (Y := Y) (fun n => (hY n).2.1) (fun n => (hY n).2.2) ?_
  have hf₀ (n : ℕ) : (Y n).a = y.a :=
    (hY n).1.symbol.trans ((KernelPath.symbol_approach (s := s)
      (hlow _ (hr₀ n)) hn.le hx (hs' _ (hr₀ n))).trans hy.symbol.symm)
  have ht₀ (n : ℕ) : (Y n).s = y.s := neg_injective ((hY n).1.time.trans hy.time.symm)
  filter_upwards [hv] with w hw
  have h₅ : U M = y.G := hU' _ hM' y (by rw [he]; exact hy)
  have h₆ (n : ℕ) : U (r n) = (Y n).G := hU' _ (hr₀ n) (Y n) (hY n).1
  refine entry_limit hσ hu hf₀ ht₀ ?_
  have hh := (hw _ hM').tendsto.comp hlim
  change Tendsto (fun n => U (r n) w) atTop (𝓝 (U M w)) at hh
  simp only [h₆,h₅] at hh
  exact hh

end Comparison
end Critical.Shield.Reset
