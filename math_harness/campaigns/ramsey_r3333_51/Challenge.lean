import Init

namespace RamseyR3333

def IsTriangleFree4Coloring (n : Nat) (c : Nat → Nat → Nat) : Prop :=
  (∀ u v, u < v → v < n → c u v < 4) ∧
  ∀ u v w, u < v → v < w → w < n → ¬ (c u v = c v w ∧ c v w = c u w)

def IsBijectionOn (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ x, x < n → f x < n) ∧
  (∀ x y, x < n → y < n → f x = f y → x = y) ∧
  (∀ y, y < n → ∃ x, x < n ∧ f x = y)

def IsColoringIso (n : Nat) (c₁ c₂ : Nat → Nat → Nat) (π σ : Nat → Nat) : Prop :=
  IsBijectionOn n π ∧
  IsBijectionOn 4 σ ∧
  ∀ u v, u < n → v < n → u ≠ v → c₂ (π u) (π v) = σ (c₁ u v)

def colorAt (tbl n u v : Nat) : Nat :=
  (tbl >>> (2 * (n * u + v))) % 4

def chungK50Table : Nat :=
  0x20000000055555555ffffffff80000000055555555ffffffff035a9eddbc5a9211870a8eccb0c5a6b77e35a68442d0a2b33e0539adebd5c9a1281078acebc05c6a7be7536a48240d2a3be30a935dbeda9c51821a870cbec0a6c57eb7a6354284a2d03eb309a53bdde9a5c81128a07bcce06a5ce77b6a5324482a0de33b0eddb35a92118c5a9eccb70a80b77ec5a6844235a6b33ed0a20debd539a12815c9acebc078a07be75c6a4824536a3be30d2a0dbeda9351821a9c5cbeca87007eb7a6c54284a6353eb3a2d00bdde9a5381129a5cbcce8a070e77b6a5c24486a53e33b2a0d5c5a921180fab23381fab6779535a684420fae8cc24fae9dd655c9a1281f0ba3283f1ba76975536a4824f0eac82cf4ead96d5a9c51821ab0f3823ab1f79675a6354284ae0fc28cae4fd69d59a5c8112baf08332baf1977656a532448eaf02cc8eaf46dd952118c5a923380fab67791fab5844235a68cc20fae9dd64fae512815c9a3283f0ba7697f1ba54824536ac82cf0ead96df4ea51821a9c53823ab0f7967ab1f54284a635c28cae0fd69dae4f581129a5c8332baf09776baf1524486a532cc8eaf06dd9eaf4f70a8eccb1fab677910a86449fd0a2b33e4fae9dd640a29116f078acebcf1ba7697018a4694f0d2a3be3f4ead96d042a1961fa870cbecab1f7967a8104964fa2d03eb3ae4fd69da2401691f8a07bccebaf197768a019446f2a0de33beaf46dd92a046119feccb70a867791fab644910a8fb33ed0a29dd64fae911640a2fcebc078a7697f1ba4694018af3be30d2ad96df4ea1961042afcbeca8707967ab1f4964a810f3eb3a2d0d69dae4f1691a240fbcce8a079776baf194468a01fe33b2a0d6dd9eaf461192a04

def twistedK50Table : Nat :=
  0x20000000055555555ffffffff80000000055555555ffffffff03d6db6b6c16186867c2cb2b20c77adda6344a11a6d33acca20d1e7e76a1d24246ac4e3e32a074dbb9da4718891a31cbb8ca05f3e6a5e50c26a520f7e2a0e0b9ca5b77893a5844b8da0b330e6e16ed7262d6214e2e42ec306fa49d7b60a791482fa18c3b0be5625ef8256e520be0260ef0db99879f1899b490cb88938f076af53ad46a05ca132af07ac09db97ce9918943298cb83de80a75deb39a45128c9a30ceb780e9779acd29449a31e8338adc05ad6feb15a16028d0ac2feb40aabff554aa800557aabff0015c161868603e38e8e17e79e9e5344a11a60cca33ae4dda77ae51d24246a332c2cea736d6dea54718891acc388b3adc799b7a550c26a52f002eaf2f516eaf65893a58448b0af8cc9b4af9dd5262d62142e23e23c6e63e67d560a79148e0acb3c8e5acb7d958256e52082fe2f2096fe2f6551899b49038bb8cb079bb8db5546a05ca1cea0f0a3dea5f1a7591894329b38bc02bb79bd46b5a45128c9acf3280badf7691b529449a312bccba036bddba4755a16028dfa3e0283fa7e56935aa800557aa800ffcaa955ffcf7c2cb2b217e79e9e14249292fd33acca24dda77ae411a44a2fc4e3e32a736d6dea4061612af31cbb8cadc799b7a1049984af0f7e2a0ef516eaf605162a06fb8da0b339b4af9dd984a0911fe2e42ec36e63e67d62602641f2fa18c3be5acb7d925a08419fbe0260ef96fe2f6596022065fcb88938f79bb8db549888185f32af07acdea5f1a712a501a4f8cb83de8b79bd46b84981468fa30ceb78adf7691ba1046918fe8338adc6bddba4768118a44f0ac2feb4fa7e56930a425690faabff001aa955ffcaa955000

def chungK50 (u v : Nat) : Nat := colorAt chungK50Table 50 u v

def twistedK50 (u v : Nat) : Nat := colorAt twistedK50Table 50 u v

theorem ramsey_3333_k49_z7x7 : ∃ c, IsTriangleFree4Coloring 49 c := by
  sorry

theorem ramsey_3333_ge_51_chung : IsTriangleFree4Coloring 50 chungK50 := by
  sorry

theorem ramsey_3333_ge_51_twisted : IsTriangleFree4Coloring 50 twistedK50 := by
  sorry

theorem ramsey_k50_non_isomorphic :
    ∀ π σ, ¬ IsColoringIso 50 chungK50 twistedK50 π σ := by
  sorry

end RamseyR3333
