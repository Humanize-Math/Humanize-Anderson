import Critical.FixedTrackCut
import Critical.MeterTruncateNear

/-! A sequence criterion for a common neighborhood of signed tests. -/
noncomputable section
namespace Critical.Tangent.Truncation
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 260000


variable {E Ω I : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : E} {A Y : ℝ} {a b : ℕ → E × ℝ}
    {f : I → E × ℝ → Ω → ℝ}

def Together (μ : Measure Ω) (f : I → E × ℝ → Ω → ℝ) (x : E) (A Y : ℝ) : Prop :=
  ∀ (k : ℕ → I) (a b : ℕ → E × ℝ), Tendsto a atTop (offsets x) →
    Tendsto b atTop (offsets x) →
    ∃ n, |average μ (f (k n)) (Real.exp ((Y+1)*A)) (a n) -
      average μ (f (k n)) (Real.exp ((Y+1)*A)) (b n)| ≤ 3*Real.exp (-A)

theorem Together.compare (h : Together μ f x A Y) :
    ∀ᶠ u in 𝓝 x, ∀ i {g : E × ℝ → Ω → ℝ} {s t : ℝ},
      Measured μ (f i) x A Y s → Measured μ g u A Y t →
      (∀ᶠ p in offsets u, f i p = g p) → |s-t| ≤ 9*Real.exp (-A) := by
  let T := Real.exp ((Y+1)*A)
  let δ := Real.exp (-A)
  have he : ∀ᶠ q in (offsets x) ×ˢ (offsets x),
      ∀ i, |average μ (f i) T q.1 - average μ (f i) T q.2| ≤ 3*δ := by
    by_contra hn
    obtain ⟨p,hp,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    simp only [not_forall] at hbad
    choose i hi using hbad
    obtain ⟨n,hs⟩ := h i _ _ (tendsto_fst.comp hp) (tendsto_snd.comp hp)
    exact hi n hs
  obtain ⟨U,hu,V,hv,hq⟩ := Filter.mem_prod_iff.mp he
  have hh : Tendsto (fun u : E => (u,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ht : 0 < T := Real.exp_pos _
  have hd : 0 < δ := Real.exp_pos _
  have hb : Real.exp (-(Y+2)*A)*T+δ+Real.exp (Y*A)/T = 3*δ := by
    unfold T δ
    rw [← Real.exp_add,← Real.exp_sub,show -(Y+2)*A+(Y+1)*A = -A by ring,
      show Y*A-(Y+1)*A = -A by ring]
    ring
  have hz (x : E) : NeBot (offsets x) := by
    let a (n : ℕ) := (x,1/((n:ℝ)+1))
    have ha : Tendsto a atTop (offsets x) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n => (by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
    exact ha.neBot
  have hp : ∀ᶠ p in offsets x, p ∈ V := hv
  filter_upwards [hh.eventually (eventually_eventually_nhds.mpr
    (eventually_nhdsWithin_iff.mp hp))] with u hu'
  rintro i g s t ⟨S,d,hs,rfl⟩ ⟨S',d',hs',rfl⟩ hfg
  have hp' : ∀ᶠ p in offsets u, p ∈ V := eventually_nhdsWithin_iff.mpr hu'
  haveI := hz x
  haveI := hz u
  obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ p in offsets x, p ∈ U from hu).and (hs.compare ht hd)).exists
  obtain ⟨b,hb',hg,hk⟩ := (hp'.and ((hs'.compare ht hd).and hfg)).exists
  have hv : |average μ (f i) T a - average μ (f i) T b| ≤ 3*δ :=
    hq (show (a,b) ∈ U ×ˢ V from ⟨ha,hb'⟩) i
  have hl : average μ (f i) T b = average μ g T b := by unfold average;rw [hk]
  rw [hb] at ha' hg
  rw [hl] at hv
  change _ ≤ 9*δ
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ha',abs_le.mp hg,abs_le.mp hv]

end Critical.Tangent.Truncation
