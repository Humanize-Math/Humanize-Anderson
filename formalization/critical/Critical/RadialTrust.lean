import Critical.RadialEntrance

/-! The first crossing has a trusted past, even when it occurs at a
post-insertion face. Continuity here is on each closed arc separately. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialTrustFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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



theorem visible (hr : AdmissibleRecord W φ q m L B J a) :
    ∀ j ≤ a.r.k, ContinuousOn (heightAt a P j) (a.r.arc j) := by
  obtain ⟨N,p,r,h,ht,hp,hd,_,_,_,rfl⟩ := hr
  intro j hj
  apply (m.track_continuous W φ q p r h ht hp hd j hj).congr
  intro t he
  exact (m.track_supply W φ q p r h ht hp hd _ hj he).symm

theorem initial_below (hr : AdmissibleRecord W φ q m L B J a)
    (hu : 2*(φ.radius+3) < Real.exp a.i.length) (rates : Contact.Rates) :
    |heightAt a P 0 (a.r.logPoint 0)| <
      rates.height φ β J * (coupling a.i.strength a.i.ε)^2 := by
  obtain ⟨N,p,r,h,ht,hp,hd,hc,_,_,rfl⟩ := hr
  change 2*(φ.radius+3) < Real.exp p.i.length at hu
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at hu
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hu
  have h₀ := m.initial_height W φ q p r h ht hp hd hD hc.le
  rw [m.track_supply W φ q p r h ht hp hd
    (p.i.y*Real.sqrt p.G.det/p.i.length - 1) (Nat.zero_le _) (r.arc_left 0)] at h₀
  exact h₀.trans_lt (rates.start φ β J p.g_positive)

theorem trusted (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : PeelControl W φ q m L B J rates e)
    (hmean : PrefixMode W φ q m L B J K rates) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k,
      withinCap a P (rates.height φ β J * a.i.variance) j → priorSafe a P j := by
  obtain ⟨e',h'⟩ := h.prefix
  have p := h'.priorMode hl hb d hmean (fun _ => h.retained_anchors hb d)
  obtain ⟨T,ht⟩ := p.uniform hT hh hk hk'
  filter_upwards [eventually_ge_atTop T] with N hn
  intro a ha hr j hj hc
  refine ht a hr.origin (hn.trans_eq ha.symm) j hj ?_
  intro i hi hp
  exact ⟨hr,hp,fun l hli => hc l (hli.trans_le hi)⟩

end MeanPath
end Critical.Shield.Method
