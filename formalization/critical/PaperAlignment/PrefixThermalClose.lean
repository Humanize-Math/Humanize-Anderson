import PaperAlignment.PrefixThermalBounds
import PaperAlignment.PrefixLogCap

/-! The capped bootstrap applies to the actual model at both smoothing times. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinClose1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : ThermalRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0



open Force.Mean.LogBound (firstRate)

theorem log_under_cap_σ (h : PeelControl_σ W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C D M : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ M ∧
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, priorSafe a P j →
      ∀ x ∈ a.r.arc j,
      nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j x →
      LogBounds_σ a P j x C D M := by
  let A := rates.height φ β J
  obtain ⟨K,D,hK,hD,hpair⟩ := even_pair_input_σ W φ m L J hm hmv hb hu
    (fun {_} v ho => Track.seed_even_σ v ho) (cap_pos A).le
  obtain ⟨U,C,_,hC,hsm⟩ := log_smooth_σ W φ m L B J hm hmv hu
  refine ⟨C,D,capConstant A,hC,hD,(cap_pos A).le,?_⟩
  filter_upwards [hpair,hsm,h (max K U) (lt_max_of_lt_left hK)] with N hf hh hid
  intro a ha hr j hj hp x hx hcap
  subst N
  have safe {l : ℕ} (hl : l ≤ j) : priorSafe a P l := fun i hi => hp _ (hi.trans_le hl)
  have past {i : ℕ} (hi : i < j) {s} (hs : s ∈ a.r.arc i) : s ≤ x :=
    (hs.2.trans (a.r.logPoint_mono hi)).trans hx.1
  have hw (l : ℕ) (hl : l ≤ j) (s) (hs : s ∈ a.r.arc l) (hst : s ≤ x) :=
    hid a rfl hr l (hl.trans hj.le) s hs (earlier hcap hl hs hst) (safe hl)
  have hpre : MeanUpTo_σ a P j x (max K U) e := by
    refine ⟨?_,fun i hi s hs ht => (hw i hi s hs ht).2.2⟩
    constructor
    · intro i hi s hs
      obtain ⟨h₁,h₂,_⟩ := hw i hi.le s hs (past hi hs)
      exact ⟨⟨h₁.first⟩,h₂⟩
    · intro s hs ht
      obtain ⟨h₁,h₂,_⟩ := hw j le_rfl s hs ht
      exact ⟨⟨h₁.first⟩,h₂⟩
  have hbase (l : ℕ) (s : ℝ) (hh : Before a j x l s) :
      level_σ a P l s ≤ capConstant A/a.i.length := by
    rw [level_same hr hmv (hh.1.trans_lt hj) (safe hh.1) hh.2.1]
    exact cap_bound hr hmv (hh.1.trans_lt hj) (safe hh.1) hh.2.1 (earlier hcap hh.1 hh.2.1 hh.2.2)
  constructor
  · intro l s h
    exact hh a rfl hr l (h.1.trans_lt hj) s h.2.1 (safe h.1)
      ((restrict_σ hpre h.1 h.2.2).mono (le_max_right K U))
  · intro l s h
    have hh := facts hr hmv (h.1.trans_lt hj) (safe h.1) h.2.1
    refine ⟨?_,hbase l s h⟩
    rw [level_same hr hmv (h.1.trans_lt hj) (safe h.1) h.2.1,hh.1]
    exact abs_nonneg _
  · intro l s h
    refine hf a rfl hr l (h.1.trans_lt hj) s h.2.1 (safe h.1)
      ((restrict_σ hpre h.1 h.2.2).mono (le_max_left K U)) ?_
    intro i hi t ht hts
    exact hbase i t (h.trans ⟨hi,ht,hts⟩)

end MeanPath
end Critical.Shield.Method
