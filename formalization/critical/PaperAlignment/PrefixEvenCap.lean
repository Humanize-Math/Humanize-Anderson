import PaperAlignment.PrefixEvenInput
import PaperAlignment.PrefixLogFaces

/-! The bootstrap for the mean only needed an integrable transient. Once
it is closed, insert the stronger initial decay in the covariance estimate. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance evenCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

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


theorem even_under_cap (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hseed : ∀ {s : Course (Space Ω) m → Prop} (b : Visit (law P : Measure (Space Ω)) s),
      b.p.Origin W φ (L+1) B → (full b).SeedEven) :
    ResidualAt W φ m L B J rates (fun t => Real.exp (-t)^2) true := by
  apply close_projection_faces hm (fun _ => sq_nonneg _)
  let A := rates.height φ β J
  obtain ⟨K,D,hK,hD,hpair⟩ := even_pair_input W φ m L J hm hmv hb hu hseed (cap_pos A).le
  obtain ⟨T,_,ht,_,h₀⟩ := log_interior h hu hm hmv hb
  refine ⟨T,D*(1+T),ht,by positivity,?_⟩
  filter_upwards [h₀,hpair,h K hK,eventually_ge_atTop (1:ℝ)] with N hf hh hid hn
  intro a ha hr j hj' hlast hp x hx hc
  have hj : j < a.r.k := hlast.resolve_left (by decide)
  subst N
  have safe {l : ℕ} (hl : l ≤ j) : priorSafe a P l := fun i hi => hp _ (hi.trans_le hl)
  have past {i : ℕ} (hi : i < j) {s} (hs : s ∈ a.r.arc i) : s ≤ x :=
    (hs.2.trans (a.r.logPoint_mono hi)).trans hx.1
  have hw (l : ℕ) (hl : l ≤ j) (s) (hs : s ∈ a.r.arc l) (hst : s ≤ x) :=
    hid a rfl hr l (hl.trans hj.le) s hs (earlier hc hl hs hst) (safe hl)
  have hpre : MeanUpTo a P j x (K) e := by
    constructor
    · intro i hi s hs
      obtain ⟨h₁,h₂⟩ := hw i hi.le s hs (past hi hs)
      exact ⟨⟨h₁.first⟩,h₂⟩
    · intro s hs ht
      obtain ⟨h₁,h₂⟩ := hw j le_rfl s hs ht
      exact ⟨⟨h₁.first⟩,h₂⟩
  have hbase (l : ℕ) (s : ℝ) (hh : Before a j x l s) :
      level a P l s ≤ capConstant A/a.i.length :=
    cap_bound hr hmv (hh.1.trans_lt hj) (safe hh.1) hh.2.1 (earlier hc hh.1 hh.2.1 hh.2.2)
  have hw' := hh a rfl hr j hj x hx hp hpre
    (fun l hl s hs hst => hbase _ _ ⟨hl,hs,hst⟩)
  have hearlier (l : ℕ) (hl : l ≤ j) (s : ℝ) (hs : s ∈ a.r.arc l) (hst : s ≤ x) :
      value a P l s ≤ T * firstRate a.i.length :=
    (hf rfl hr l (hl.trans_lt hj) (safe hl) s hs (earlier hc hl hs hst)).1
  have hN := a.i.length_pos
  have hpos := (inv_nonneg.mpr hN.le).trans (Mean.LogBound.inv_rate hn)
  refine ⟨hearlier _ le_rfl _ hx le_rfl,?_⟩
  have hweight := hw' (T*firstRate a.i.length) (by positivity) hearlier
  have he : D ≤ D*(1+T) := le_mul_of_one_le_right hD (le_add_of_nonneg_right ht)
  refine hweight.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hN.le)
    (sq_nonneg (Real.exp (-(x-a.r.logPoint 0))))
  have h₂ := mul_le_mul_of_nonneg_left (Mean.LogBound.second_rate hn) hD
  rw [add_assoc]
  refine add_le_add h₁ ((add_le_add h₂ le_rfl).trans_eq ?_)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

end MeanPath
end Critical.Shield.Method
